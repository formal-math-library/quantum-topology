import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated.Recognition
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian

universe w w' w'' t v u v₁ u₁

open CategoryTheory MonoidalCategory Limits
open Opposite MorphismProperty HomotopicalAlgebra

namespace RecognitionSanity

variable {C : Type u}
variable [Category.{v} C]

/-- Characterisation: a class of weak equivalences contains every isomorphism (an isomorphism is a
retract of an identity). The two-out-of-three property with identities alone does not force this.
Catalogue: ht-def-class-of-weak-equivalences-2-out-of-3-property. -/
theorem isomorphisms_le_of_isWeakEquivalenceClass
    (P : MorphismProperty C) [P.IsWeakEquivalenceClass] : isomorphisms C ≤ P :=
  isomorphisms_le_of_containsIdentities P

/-- Agreement: the weak equivalences of a model category form a class of weak equivalences.
Catalogue: ht-def-class-of-weak-equivalences-2-out-of-3-property. -/
theorem weakEquivalences_isWeakEquivalenceClass
    [ModelCategory C] : (weakEquivalences C).IsWeakEquivalenceClass := {}

/-- Non-instance: the monomorphisms of types are not a class of weak equivalences. The
composite `Empty ⟶ Bool ⟶ Unit` and its first factor are monomorphisms, but the second is not.
Catalogue: ht-def-class-of-weak-equivalences-2-out-of-3-property. -/
theorem not_isWeakEquivalenceClass_monomorphisms : ¬
    (monomorphisms (Type)).IsWeakEquivalenceClass := by
  intro hcls
  let e : Empty ⟶ Bool := TypeCat.ofHom Empty.elim
  let q : Bool ⟶ Unit := TypeCat.ofHom fun _ ↦ ()
  have he : Mono e := (mono_iff_injective e).2 fun z ↦ z.elim
  have heq : Mono (e ≫ q) := (mono_iff_injective _).2 fun z ↦ z.elim
  have hq : monomorphisms (Type) q :=
    (monomorphisms (Type)).of_precomp (W' := monomorphisms (Type)) e q he heq
  have collapse : (true : Bool) = false :=
    (mono_iff_injective q).1 hq (a₁ := true) (a₂ := false) (Subsingleton.elim _ _)
  exact absurd collapse (by decide)

section Cells

variable {K : Type t} {S T : K → C}
variable (i : ∀ k, S k ⟶ T k)

/-- With no maps in `I`, every attaching step is an isomorphism. -/
theorem pushouts_coproducts_le_isomorphisms
    [IsEmpty K] : (coproducts.{w} (ofHoms i)).pushouts ≤ isomorphisms C := by
  rw [pushouts_le_iff]
  have hstable : IsStableUnderCoproducts.{w} (isomorphisms C) := {}
  rw [coproducts_le_iff]
  rintro _ _ _ ⟨k⟩
  exact (IsEmpty.false k).elim

/-- With no maps in `I`, a relative `I`-cell complex is an isomorphism. -/
theorem isIso_of_relativeCellComplex_of_isEmpty
    [IsEmpty K] {L : Type w''} [LinearOrder L] [OrderBot L] [SuccOrder L]
    [WellFoundedLT L] {U V : C} {p : U ⟶ V}
    (x : RelativeCellComplex.{w} (fun (_ : L) ↦ i) p) : IsIso p := by
  let seq := (RelativeCellComplex.transfiniteCompositionOfShape i x).ofLE <|
    pushouts_coproducts_le_isomorphisms i
  exact seq.isIso

/-- With no maps in `I`, every functor preserves the colimit of a relative `I`-cell
complex (its sequence is constant up to isomorphism). -/
theorem preservesColimit_of_isEmpty
    [IsEmpty K] {L : Type w''} [LinearOrder L] [OrderBot L] [SuccOrder L]
    [WellFoundedLT L] {U V : C} {p : U ⟶ V}
    (x : RelativeCellComplex.{w} (fun (_ : L) ↦ i) p)
    {E : Type u₁} [Category.{v₁} E] (H : C ⥤ E) :
    PreservesColimit x.F H := by
  have hL : Nonempty L := ⟨⊥⟩
  let seq := (RelativeCellComplex.transfiniteCompositionOfShape i x).ofLE <|
    pushouts_coproducts_le_isomorphisms i
  have hbot : IsIso (x.incl.app ⊥) := (inferInstance : IsIso (seq.incl.app ⊥))
  have hleg : IsIso ((H.mapCocone (Cocone.mk V x.incl)).ι.app ⊥) :=
    inferInstanceAs (IsIso (H.map (x.incl.app ⊥)))
  have hstat : (x.F ⋙ H).IsEventuallyConstantFrom ⊥ := by
    intro l ψ
    have hψ : IsIso (x.F.map ψ) := (inferInstance : IsIso (seq.F.map ψ))
    exact inferInstanceAs (IsIso (H.map (x.F.map ψ)))
  exact preservesColimit_of_preserves_colimit_cocone x.isColimit (hstat.isColimitOfIsIso _)

/-- Degenerate case: if `I` is empty, every object is `κ`-small with respect to `I`, for every
cardinal `κ`. An absolute smallness, one that ignores `I`, would fail here.
Catalogue: ht-def-smallness-with-respect-to-a-class-of-maps. -/
theorem isCardinalCellSmall_of_isEmpty
    [IsEmpty K] (Z : C) (μ : Cardinal.{w'}) : IsCardinalCellSmall.{w} i Z μ := by
  intro _ _ _ _ _ _ _ x
  exact preservesColimit_of_isEmpty i x _

/-- Agreement: a `κ`-presentable object (`κ` regular; `M(X, -)` preserves `κ`-filtered
colimits) is `κ`-small with respect to every set `I`. This fails if `λ` may be singular.
Catalogue: ht-def-smallness-with-respect-to-a-class-of-maps. -/
theorem isCardinalCellSmall_of_isCardinalPresentable
    (Z : C) (μ : Cardinal.{w'}) [Fact μ.IsRegular]
    [IsCardinalPresentable Z μ] : IsCardinalCellSmall.{w} i Z μ := by
  intro ν _ _ hν _ _ _ x
  have hfil : IsCardinalFiltered ν.ord.ToType μ := IsCardinalFiltered.of_le ν.ord.ToType hν
  have hacc := Functor.IsCardinalAccessible.preservesColimitOfShape (F := coyoneda.obj (op Z))
    μ ν.ord.ToType
  infer_instance

/-- Characterisation: `κ`-smallness with respect to `I` passes to every larger cardinal `κ'`, so
an object small with respect to `I` is `κ'`-small for all large `κ'`.
Catalogue: ht-def-smallness-with-respect-to-a-class-of-maps. -/
theorem isCardinalCellSmall_of_le {Z : C}
    {μ ν : Cardinal.{w'}} (small : IsCardinalCellSmall.{w} i Z μ)
    (hμν : μ ≤ ν) : IsCardinalCellSmall.{w} i Z ν := by
  intro ξ _ _ hξ
  exact small ξ (hμν.trans hξ)

/-- Degenerate case: if `I` is empty, every object is compact with respect to `I`. Compactness
in the absolute sense (`M(X, -)` preserving all sequential colimits) fails for `ℕ` in `Type`.
Catalogue: ht-def-compactness-with-respect-to-a-class-of-maps. -/
theorem isCellCompact_of_isEmpty
    [IsEmpty K] (Z : C) : IsCellCompact.{w} i Z := by
  intro _ _ _ x
  exact preservesColimit_of_isEmpty i x _

/-- Agreement: if every domain of `I` is finitely presentable (`ℵ₀`-presentable), `I` permits
the compact object argument.
Catalogue: ht-def-compactness-with-respect-to-a-class-of-maps. -/
theorem permitsCompactObjectArgument_of_isFinitelyPresentable (hS : ∀ k,
    IsFinitelyPresentable.{0} (S k)) : PermitsCompactObjectArgument.{w} i := by
  have hreg : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hfil : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    Iff.mpr (isCardinalFiltered_aleph0_iff ℕ) inferInstance
  intro k _ _ _ x
  have hk := hS k
  have hacc := Functor.IsCardinalAccessible.preservesColimitOfShape
    (F := coyoneda.obj (op (S k)))
    Cardinal.aleph0.{0} ℕ
  infer_instance

/-- The sequence `n ↦ {k : ℕ | k < n}` of types, with the inclusions. -/
def initialSegments : ℕ ⥤ Type :=
  { obj := fun m ↦ {j : ℕ // j < m}
    map := fun ψ ↦ TypeCat.ofHom fun y ↦
      ⟨y.1, y.2.trans_le (leOfHom ψ)⟩ }

/-- `{k | k < n + 1}` is obtained from `{k | k < n}` by attaching one cell `∅ ⟶ ∗`. -/
theorem pushouts_coproducts_initialSegments_map (m : ℕ) : (coproducts.{0} (ofHoms
    fun _ : Unit ↦ (TypeCat.ofHom PEmpty.elim : (PEmpty : Type) ⟶ PUnit))).pushouts
      (initialSegments.map <| homOfLE <| Order.le_succ m) := by
  let inc := initialSegments.map (homOfLE (Order.le_succ m))
  let pt : (PUnit : Type) ⟶ initialSegments.obj (Order.succ m) := TypeCat.ofHom fun _ ↦
    ⟨m, Order.lt_succ m⟩
  have hcoprod : Nonempty (IsColimit (BinaryCofan.mk inc pt)) := by
    rewrite [Types.binaryCofan_isColimit_iff]
    refine ⟨fun y z hyz ↦ Subtype.ext (congrArg Subtype.val hyz :), fun _ _ _ ↦ rfl, ⟨?_, ?_⟩⟩
    · -- the new point `m` lies outside the smaller segment
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, rfl⟩ ⟨_, hy⟩
      have hm : m = y.1 := congrArg Subtype.val hy
      exact y.2.ne hm.symm
    · -- a point of the larger segment is either below `m` or equal to it
      rw [codisjoint_iff]
      refine Set.eq_univ_of_forall ?_
      rintro ⟨j, hj⟩
      rcases (Order.lt_succ_iff.1 hj).lt_or_eq with hjm | rfl
      · exact Or.inl ⟨⟨j, hjm⟩, rfl⟩
      · exact Or.inr ⟨PUnit.unit, rfl⟩
  have hmap : Types.isInitialPEmpty.to PUnit = (TypeCat.ofHom PEmpty.elim :
      (PEmpty : Type) ⟶ PUnit) := Types.isInitialPEmpty.hom_ext _ _
  have hsq := IsPushout.of_is_coproduct' hcoprod.some Types.isInitialPEmpty
  exact ⟨_, _, _, _, _, le_coproducts _ _ (ofHoms.mk ()), hmap ▸ hsq⟩

/-- Non-instance: in `Type`, with `I = {∅ ⟶ ∗}`, the object `ℕ` is not compact with respect to
`I`. The relative `I`-cell `ω`-complex `Z_n = {k | k < n}` attaches one point at each stage and
has colimit `ℕ`; the identity of `ℕ` factors through no `Z_n`. The constant-true predicate
fails here. This is the ⸢not compact⸣ half of May–Ponto's Remark 15.1.9.
Catalogue: ht-def-compactness-with-respect-to-a-class-of-maps. -/
theorem not_isCellCompact_nat : ¬ IsCellCompact.{0}
    (fun _ : Unit ↦ (TypeCat.ofHom PEmpty.elim : (PEmpty : Type) ⟶ PUnit)) ℕ := by
  intro hℕ
  let emb : initialSegments ⟶ (Functor.const ℕ).obj ℕ :=
    { app := fun _ ↦ TypeCat.ofHom Subtype.val }
  have hemb : IsColimit (Cocone.mk ℕ emb) :=
    Types.FilteredColimit.isColimitOf _ _ (fun j ↦ ⟨j + 1, ⟨j, j.lt_succ_self⟩, rfl⟩)
      (fun a b _ _ hab ↦ ⟨max a b, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _),
        Subtype.ext hab⟩)
  let tower : RelativeCellComplex.{0} (fun (_ : ℕ) ↦ fun _ : Unit ↦
      (TypeCat.ofHom PEmpty.elim : (PEmpty : Type) ⟶ PUnit)) (emb.app ⊥) :=
    { F := initialSegments
      isoBot := Iso.refl _
      incl := emb
      isColimit := hemb
      attachCells j _ :=
        ((nonempty_attachCells_iff _ _).2 (pushouts_coproducts_initialSegments_map j)).some }
  have hpres := hℕ (emb.app ⊥) tower
  -- the identity of `ℕ` would then land in a bounded segment
  obtain ⟨m, σ, hσ⟩ :=
    Types.jointly_surjective _ (isColimitOfPreserves (coyoneda.obj (op ℕ)) tower.isColimit)
      (𝟙 ℕ : ℕ ⟶ ℕ)
  let σ' : ℕ ⟶ initialSegments.obj m := σ
  have hm := ConcreteCategory.congr_hom hσ m
  exact (σ' m).2.ne hm

/-- A retract of a retract of a map in `P` is a retract of a map in `P`. -/
theorem retracts_isStableUnderRetracts
    (Q : MorphismProperty C) : Q.retracts.IsStableUnderRetracts := by
  refine ⟨fun ρ hρ ↦ ?_⟩
  obtain ⟨_, _, _, σ, hσ⟩ := hρ
  exact ⟨_, _, _, ρ.trans σ, hσ⟩

/-- Characterisation: `C(I)` is closed under retracts, whether or not `I` is compact. The class
of relative `I`-cell complexes alone is not.
Catalogue: ht-def-cellular-class-generated-by-i. -/
theorem cellularClass_isStableUnderRetracts : (cellularClass.{w, w'} i).IsStableUnderRetracts := by
  have stabSeq := retracts_isStableUnderRetracts (C := C)
    fun _ _ p ↦ IsSequentialRelativeCellComplex.{w} i p
  have stabAll := retracts_isStableUnderRetracts (C := C)
    fun _ _ p ↦ IsRelativeCellComplex.{w, w'} i p
  refine ⟨fun ρ hρ ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
  · have hq := hρ.1 hc
    exact of_retract (P := retracts fun _ _ p ↦ IsSequentialRelativeCellComplex.{w} i p) ρ hq
  · have hq := hρ.2 hc
    exact of_retract (P := retracts fun _ _ p ↦ IsRelativeCellComplex.{w, w'} i p) ρ hq

/-- Characterisation: every sequential relative `I`-cell complex lies in `C(I)`, whether or not
`I` is compact.
Catalogue: ht-def-cellular-class-generated-by-i. -/
theorem cellularClass_of_isSequential {U V : C}
    {p : U ⟶ V} (hp : IsSequentialRelativeCellComplex.{w} i p) :
    cellularClass.{w, 0} i p := by
  obtain ⟨x⟩ := hp
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact ⟨_, _, p, { i := 𝟙 _, r := 𝟙 _ }, ⟨x⟩⟩
  · exact ⟨_, _, p, { i := 𝟙 _, r := 𝟙 _ }, ℕ, inferInstance, inferInstance, inferInstance,
      inferInstance, ⟨x⟩⟩

/-- Degenerate case: if `I` is empty, every map of `C(I)` is an isomorphism. This fails for the maps
with the right lifting property against `I`: these are then all maps.
Catalogue: ht-def-cellular-class-generated-by-i. -/
theorem isIso_of_cellularClass_of_isEmpty
    [IsEmpty K] {U V : C} {p : U ⟶ V}
    (hp : cellularClass.{w, w'} i p) : IsIso p := by
  by_cases hc : PermitsCompactObjectArgument.{w} i
  · obtain ⟨_, _, _, ρ, ⟨x⟩⟩ := hp.1 hc
    exact of_retract (P := isomorphisms C) ρ (isIso_of_relativeCellComplex_of_isEmpty i x)
  · obtain ⟨_, _, _, ρ, _, _, _, _, _, ⟨x⟩⟩ := hp.2 hc
    exact of_retract (P := isomorphisms C) ρ (isIso_of_relativeCellComplex_of_isEmpty i x)

end Cells

section Model

variable [ModelCategory C]

/-- Characterisation: every generating cofibration is a cofibration (`I ⊆ □(I□) = C`).
Catalogue: ht-def-compactly-generated-model-structure. -/
theorem cofibration_generators_i
    (gens : ModelCategory.Generators.{w} C) (k : gens.ιI) : Cofibration (gens.i k) := by
  rw [cofibration_iff]
  rw [← trivialFibrations_llp, ← gens.rlp_I]
  refine le_llp_rlp _ _ ?_
  exact ofHoms.mk k

/-- Characterisation: every generating acyclic cofibration is a cofibration and a weak
equivalence (`J ⊆ □(J□) = C ∩ W`). This fails if the roles of `I` and `J` are exchanged.
Catalogue: ht-def-compactly-generated-model-structure. -/
theorem trivialCofibration_generators_j
    (gens : ModelCategory.Generators.{w} C) (k : gens.ιJ) :
    Cofibration (gens.j k) ∧ WeakEquivalence (gens.j k) := by
  rw [← mem_trivialCofibrations_iff]
  rw [← fibrations_llp, ← gens.rlp_J]
  refine le_llp_rlp _ _ ?_
  exact ofHoms.mk k

/-- Agreement: MMSS's compact generation implies May–Ponto's, when the objects `U X` are weak
Hausdorff, as are all objects there. The Cofibration Hypothesis makes the stages of a relative
`I`-cell `ω`-complex h-cofibrations after `U`, and compactness relative to h-cofibration sequences
then applies.
Catalogue: ht-def-compactly-generated-model-structure. -/
theorem isCompactlyGenerated_of_along
    {D : Type u₁} [Category.{v₁} D] [MonoidalLeftAction TopCat.{w''} D]
    (U : C ⥤ D) (hU : ∀ X, ComplementaryLemmas.IsWeakHausdorff (U.obj X))
    (h : ModelCategory.IsCompactlyGeneratedAlong.{w} C U) :
    ModelCategory.IsCompactlyGenerated.{w}
      C := by
  obtain ⟨lims, colims, gens, cofI, cofJ, smallI, smallJ⟩ := h
  refine ⟨lims, colims, gens, ?_, ?_⟩
  · intro k _ _ _ x
    refine smallI k x.F (fun m ↦ ?_) fun _ ↦ hU _
    refine cofI.pushouts_coproducts_le _ ?_
    exact (x.attachCells m (not_isMax m)).pushouts_coproducts
  · intro k _ _ _ x
    refine smallJ k x.F (fun m ↦ ?_) fun _ ↦ hU _
    refine cofJ.pushouts_coproducts_le _ ?_
    exact (x.attachCells m (not_isMax m)).pushouts_coproducts

end Model

/-- The quasi-isomorphisms of chain complexes of abelian groups (`ℤ`-modules) form a class of weak
equivalences: they contain the identities, are closed under retracts and satisfy two-out-of-three.
They are neither all maps nor only the isomorphisms.
Catalogue: ht-def-class-of-weak-equivalences-2-out-of-3-property. -/
theorem quasiIso_prepWitness : (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ)).IsWeakEquivalenceClass where

noncomputable section TruncPrep

namespace TruncPrep

/-- In `Type`, an injection has the left lifting property against a surjection. -/
theorem types_hasLiftingProperty {P Q M N : Type}
    (m : P ⟶ Q) (e : M ⟶ N) (inj : Function.Injective m)
    (surj : Function.Surjective e) : HasLiftingProperty m e := by
  refine ⟨fun {top bot} sq ↦ ?_⟩
  -- each point of `Q` has an admissible value, and we choose one for every point
  have values : ∀ q : Q, ∃ z : M, e z = bot q ∧ ∀ a : P, m a = q → top a = z := by
    intro q
    by_cases hq : ∃ a, m a = q
    · obtain ⟨a, rfl⟩ := hq
      exact ⟨top a, ConcreteCategory.congr_hom sq.w a, fun a' h ↦ by rw [inj h]⟩
    · obtain ⟨z, hz⟩ := surj (bot q)
      exact ⟨z, hz, fun a h ↦ (hq ⟨a, h⟩).elim⟩
  choose d hd hd' using values
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom d) ?_ ?_⟩⟩
  · ext a
    exact (hd' _ a rfl).symm
  · ext q
    exact hd q

/-- A map into the empty type has the left lifting property against every map. -/
theorem types_hasLiftingProperty_of_isEmpty {P Q M N : Type}
    (m : P ⟶ Q) (e : M ⟶ N) [IsEmpty Q] : HasLiftingProperty m e := by
  refine ⟨fun _ ↦ ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun q ↦ isEmptyElim q) ?_ ?_⟩⟩⟩
  · ext a
    exact isEmptyElim (m a)
  · ext q
    exact isEmptyElim q

/-- Weak equivalences of the (−1)-truncated model structure on `Type`, the maps
`f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
abbrev truncWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨fun P Q _ ↦
  (Nonempty P ↔ Nonempty Q)⟩

/-- Fibrations of the (−1)-truncated model structure, the surjections and the maps out of
the empty type. -/
abbrev truncFibrations : CategoryWithFibrations Type := ⟨fun P _ e ↦
  IsEmpty P ∨ Function.Surjective e⟩

/-- Cofibrations of the (−1)-truncated model structure, the injections. -/
abbrev truncCofibrations : CategoryWithCofibrations Type := ⟨monomorphisms Type⟩

attribute [local instance]
  truncWeakEquivalences truncFibrations truncCofibrations

/-- The weak equivalences of the (−1)-truncated structure, unfolded. -/
theorem trunc_weakEquivalences_iff {P Q : Type} (k : P ⟶ Q) :
    weakEquivalences Type k ↔ (Nonempty P ↔ Nonempty Q) := Iff.rfl

/-- The fibrations of the (−1)-truncated structure, unfolded. -/
theorem trunc_fibrations_iff {P Q : Type} (k : P ⟶ Q) :
    fibrations Type k ↔ IsEmpty P ∨ Function.Surjective k := Iff.rfl

/-- The cofibrations of the (−1)-truncated structure are the injections. -/
theorem trunc_cofibrations_iff {P Q : Type} (k : P ⟶ Q) :
    cofibrations Type k ↔ Function.Injective k := mono_iff_injective k

/-- A trivial fibration of the (−1)-truncated structure is a surjection. -/
theorem trunc_surjective_of_trivialFibration {P Q : Type} (k : P ⟶ Q)
    (hk : trivialFibrations Type k) :
    Function.Surjective k := by
  obtain ⟨kfib, kwe⟩ := hk
  refine ((trunc_fibrations_iff k).1 kfib).elim (fun hP q ↦ ?_) id
  obtain ⟨a⟩ := ((trunc_weakEquivalences_iff k).1 kwe).2 ⟨q⟩
  exact (hP.false a).elim

/-- The trivial fibrations of the (−1)-truncated structure are the surjections. -/
theorem trunc_trivialFibrations_iff {P Q : Type} (k : P ⟶ Q) :
    trivialFibrations Type k ↔ Function.Surjective k := by
  refine ⟨trunc_surjective_of_trivialFibration k, fun surj ↦ ⟨Or.inr surj, ?_, ?_⟩⟩
  · rintro ⟨a⟩
    exact ⟨k a⟩
  · rintro ⟨q⟩
    obtain ⟨a, _⟩ := surj q
    exact ⟨a⟩

/-- The (−1)-truncated weak equivalences satisfy two-out-of-three. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h₁ h₂ :=
    ((trunc_weakEquivalences_iff _).1 h₁).trans ((trunc_weakEquivalences_iff _).1 h₂)
  of_postcomp _ _ h₂ h₁₂ :=
    ((trunc_weakEquivalences_iff _).1 h₁₂).trans ((trunc_weakEquivalences_iff _).1 h₂).symm
  of_precomp _ _ h₁ h₁₂ :=
    ((trunc_weakEquivalences_iff _).1 h₁).symm.trans ((trunc_weakEquivalences_iff _).1 h₁₂)

/-- The (−1)-truncated weak equivalences are stable under retracts. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts := by
  refine ⟨fun ρ hρ ↦ ?_⟩
  have big := (trunc_weakEquivalences_iff _).1 hρ
  refine (trunc_weakEquivalences_iff _).2 ⟨?_, ?_⟩
  · rintro ⟨a⟩
    obtain ⟨b⟩ := big.1 ⟨ρ.i.left a⟩
    exact ⟨ρ.r.right b⟩
  · rintro ⟨b⟩
    obtain ⟨a⟩ := big.2 ⟨ρ.i.right b⟩
    exact ⟨ρ.r.left a⟩

/-- The (−1)-truncated fibrations are stable under retracts. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts := by
  refine ⟨fun ρ hρ ↦ ?_⟩
  rcases hρ with hnone | honto
  · exact Or.inl ⟨fun a ↦ hnone.false (ρ.i.left a)⟩
  · refine Or.inr fun b ↦ ?_
    -- lift the image of `b` in the larger target, then retract the lift
    obtain ⟨c, hc⟩ := honto (ρ.i.right b)
    refine ⟨ρ.r.left c, ?_⟩
    have square := ConcreteCategory.congr_hom ρ.r.w c
    have back := ConcreteCategory.congr_hom ρ.retract_right b
    simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at square back
    rw [square, hc, back]
    rfl

/-- The (−1)-truncated cofibrations are stable under retracts. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  inferInstanceAs (monomorphisms Type).IsStableUnderRetracts

/-- Trivial cofibrations lift against fibrations (CM4a). -/
theorem trunc_cm4a {P Q M N : Type} (m : P ⟶ Q) (e : M ⟶ N)
    [Cofibration m] [WeakEquivalence m] [Fibration e] : HasLiftingProperty m e := by
  have inj := (trunc_cofibrations_iff m).1 (mem_cofibrations m)
  have inhab := (trunc_weakEquivalences_iff m).1 (mem_weakEquivalences m)
  rcases (trunc_fibrations_iff e).1 (mem_fibrations e) with hM | surj
  · refine ⟨fun {top _} sq ↦ ?_⟩
    have hQ : IsEmpty Q := by
      refine ⟨fun q ↦ ?_⟩
      obtain ⟨a⟩ := inhab.2 ⟨q⟩
      exact hM.false (top a)
    exact (types_hasLiftingProperty_of_isEmpty m e).sq_hasLift sq
  · exact types_hasLiftingProperty m e inj surj

/-- Cofibrations lift against trivial fibrations (CM4b). -/
theorem trunc_cm4b {P Q M N : Type} (m : P ⟶ Q) (e : M ⟶ N)
    [Cofibration m] [Fibration e] [WeakEquivalence e] : HasLiftingProperty m e := by
  have triv : trivialFibrations Type e := ⟨mem_fibrations e, mem_weakEquivalences e⟩
  have inj := (trunc_cofibrations_iff m).1 (mem_cofibrations m)
  exact types_hasLiftingProperty m e inj ((trunc_trivialFibrations_iff e).1 triv)

/-- Factorization as a trivial cofibration followed by a fibration (CM5a). -/
instance trunc_cm5a : MorphismProperty.HasFactorization
    (trivialCofibrations Type) (fibrations Type) :=
  ⟨fun {P Q} k ↦ by
    refine ⟨⟨P ⊕ (P × Q), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun a ↦ k a) (fun c ↦ c.2)), by ext; rfl,
      ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · rintro ⟨a⟩
      exact ⟨Sum.inl a⟩
    · rintro ⟨a | c⟩
      · exact ⟨a⟩
      · exact ⟨c.1⟩
    · rcases isEmpty_or_nonempty P with hP | hP
      · exact Or.inl ⟨fun s ↦ s.elim (fun a ↦ hP.false a) (fun c ↦ hP.false c.1)⟩
      · exact Or.inr fun b ↦ ⟨Sum.inr (hP.some, b), rfl⟩⟩

/-- Factorization as a cofibration followed by a trivial fibration (CM5b). -/
instance trunc_cm5b : MorphismProperty.HasFactorization
    (cofibrations Type) (trivialFibrations Type) :=
  ⟨fun {P Q} k ↦ ⟨⟨P ⊕ Q, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun a ↦ k a) id), by ext; rfl,
    (trunc_cofibrations_iff _).2 Sum.inl_injective, (trunc_trivialFibrations_iff _).2
      fun b ↦ ⟨Sum.inr b, rfl⟩⟩⟩⟩

/-- The (−1)-truncated model structure on `Type`: cofibrations the injections, weak
equivalences the maps `f : X ⟶ Y` with `Nonempty X ↔ Nonempty Y`, fibrations the surjections and
the maps out of the empty type. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The generating cofibration `∅ ⟶ 1`. -/
def truncI : (PEmpty : Type) ⟶ PUnit :=
  TypeCat.ofHom PEmpty.elim

/-- The generating trivial cofibration `1 ⟶ 2`, picking `false`. -/
def truncJ : (PUnit : Type) ⟶ Bool :=
  TypeCat.ofHom fun _ ↦ false

/-- The maps with the right lifting property against `∅ ⟶ 1` are the surjections. -/
theorem truncI_rlp :
    (ofHoms fun _ : Unit ↦ truncI).rlp = trivialFibrations Type := by
  ext M N e
  rw [rlp_ofHoms_iff_hasLiftingProperty Unit]
  rw [trunc_trivialFibrations_iff]
  constructor
  · intro hlift b
    have sq : CommSq (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ M) truncI e
        (TypeCat.ofHom fun _ ↦ b) :=
      ⟨by ext z; exact z.elim⟩
    have hb := ConcreteCategory.congr_hom sq.fac_right PUnit.unit
    exact ⟨sq.lift PUnit.unit, hb⟩
  · intro surj
    exact types_hasLiftingProperty _ e (fun z ↦ z.elim) surj

/-- The maps with the right lifting property against `1 ⟶ 2` are the fibrations. -/
theorem truncJ_rlp :
    (ofHoms fun _ : Unit ↦ truncJ).rlp = fibrations Type := by
  ext M N e
  rw [rlp_ofHoms_iff_hasLiftingProperty Unit]
  rw [trunc_fibrations_iff]
  constructor
  · intro hlift
    rcases isEmpty_or_nonempty M with hM | hM
    · exact Or.inl hM
    · obtain ⟨a⟩ := hM
      refine Or.inr fun b ↦ ?_
      have sq : CommSq (TypeCat.ofHom fun _ ↦ a : PUnit ⟶ M) truncJ e
          (TypeCat.ofHom fun t ↦ if t then b else e a) :=
        ⟨by ext; rfl⟩
      have hb := ConcreteCategory.congr_hom sq.fac_right true
      exact ⟨sq.lift true, hb⟩
  · rintro (hM | surj)
    · exact ⟨fun {top _} _ ↦ (hM.false (top PUnit.unit)).elim⟩
    · exact types_hasLiftingProperty _ e (fun _ _ _ ↦ rfl) surj

/-- A finite type is finitely presentable in `Type`. -/
theorem isFinitelyPresentable_of_finite (S : Type) [Finite S] : IsFinitelyPresentable.{0} S := by
  have hreg : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable

end TruncPrep

open TruncPrep

attribute [local instance]
  truncWeakEquivalences truncFibrations
  truncCofibrations truncModelCategory

/-- The generating sets of the (−1)-truncated model structure on `Type`: the generating
cofibration `I = {∅ ⟶ 1}` and the generating acyclic cofibration `J = {1 ⟶ 2}`, with `J□` the
fibrations and `I□` the acyclic fibrations (the surjections). Neither `I` nor `J` is empty, and
neither map is an isomorphism.
Catalogue: ht-def-compactly-generated-model-structure. -/
def truncGenerators_prepWitness :
    ModelCategory.Generators.{0} Type where
  ιI := Unit
  A _ := PEmpty
  B _ := PUnit
  i _ := truncI
  ιJ := Unit
  K _ := PUnit
  L _ := Bool
  j _ := truncJ
  rlp_J := truncJ_rlp
  rlp_I := truncI_rlp

/-- The (−1)-truncated model structure on `Type` is compactly generated: `Type` is complete and
cocomplete, and it is generated by `I = {∅ ⟶ 1}` and `J = {1 ⟶ 2}`, whose domains `∅` and `1`
are finite, hence compact with respect to every set of maps.
Catalogue: ht-def-compactly-generated-model-structure. -/
theorem isCompactlyGenerated_prepWitness : ModelCategory.IsCompactlyGenerated.{0} Type := by
  refine ⟨inferInstance, inferInstance, ⟨truncGenerators_prepWitness, ?_, ?_⟩⟩
  · exact permitsCompactObjectArgument_of_isFinitelyPresentable _
      fun _ ↦ isFinitelyPresentable_of_finite PEmpty
  · exact permitsCompactObjectArgument_of_isFinitelyPresentable _
      fun _ ↦ isFinitelyPresentable_of_finite PUnit

end TruncPrep

end RecognitionSanity

open CategoryTheory HomotopicalAlgebra Limits
open MorphismProperty Opposite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.CompactlyGenerated.Recognition

/-- The quasi-isomorphisms of chain complexes of abelian groups form a class of weak
equivalences: they contain the identities, are closed under retracts and satisfy two-out-of-three.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.1.4; May, Ponto, More Concise Algebraic Topology.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.0.1; Lemma 3.0.2 and the remark after it (the definition); Dugger, A primer on homotopy
colimits; the quasi-isomorphisms are the weak equivalences of the model structures on chain
complexes. -/
instance quasiIso_isWeakEquivalenceClass : (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ)).IsWeakEquivalenceClass where

section TruncatedSet

/-- In `Type`, an injection has the left lifting property against a surjection. -/
theorem types_hasLiftingProperty {P Q M N : Type}
    (m : P ⟶ Q) (e : M ⟶ N) (inj : Function.Injective m)
    (surj : Function.Surjective e) : HasLiftingProperty m e := by
  refine ⟨fun {top bot} sq ↦ ?_⟩
  -- each point of `Q` has an admissible value, and we choose one for every point
  have values : ∀ q : Q, ∃ z : M, e z = bot q ∧ ∀ a : P, m a = q → top a = z := by
    intro q
    by_cases hq : ∃ a, m a = q
    · obtain ⟨a, rfl⟩ := hq
      exact ⟨top a, ConcreteCategory.congr_hom sq.w a, fun a' h ↦ by rw [inj h]⟩
    · obtain ⟨z, hz⟩ := surj (bot q)
      exact ⟨z, hz, fun a h ↦ (hq ⟨a, h⟩).elim⟩
  choose d hd hd' using values
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom d) ?_ ?_⟩⟩
  · ext a
    exact (hd' _ a rfl).symm
  · ext q
    exact hd q

/-- A map into the empty type has the left lifting property against every map. -/
theorem types_hasLiftingProperty_of_isEmpty {P Q M N : Type}
    (m : P ⟶ Q) (e : M ⟶ N) [IsEmpty Q] : HasLiftingProperty m e := by
  refine ⟨fun _ ↦ ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun q ↦ isEmptyElim q) ?_ ?_⟩⟩⟩
  · ext a
    exact isEmptyElim (m a)
  · ext q
    exact isEmptyElim q

/-- Weak equivalences of the (−1)-truncated model structure on `Type`, the maps
`f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
abbrev truncWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨fun P Q _ ↦
  (Nonempty P ↔ Nonempty Q)⟩

/-- Fibrations of the (−1)-truncated model structure, the surjections and the maps out of
the empty type. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun M _ e ↦ IsEmpty M ∨ Function.Surjective e⟩

/-- Cofibrations of the (−1)-truncated model structure, the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨monomorphisms Type⟩

attribute [local instance]
  truncWeakEquivalences truncFibrations
  truncCofibrations

/-- The weak equivalences of the (−1)-truncated structure, unfolded. -/
theorem trunc_weakEquivalences_iff
    {P Q : Type} (k : P ⟶ Q) : weakEquivalences Type k ↔ (Nonempty P ↔ Nonempty Q) :=
  Iff.rfl

/-- The fibrations of the (−1)-truncated structure, unfolded. -/
theorem trunc_fibrations_iff
    {P Q : Type} (k : P ⟶ Q) : fibrations Type k ↔ IsEmpty P ∨ Function.Surjective k :=
  Iff.rfl

/-- The cofibrations of the (−1)-truncated structure are the injections. -/
theorem trunc_cofibrations_iff
    {P Q : Type} (k : P ⟶ Q) : cofibrations Type k ↔ Function.Injective k :=
  mono_iff_injective k

/-- A trivial fibration of the (−1)-truncated structure is a surjection. -/
theorem trunc_surjective_of_trivialFibration
    {P Q : Type} (k : P ⟶ Q) (triv : trivialFibrations Type k) :
    Function.Surjective k := by
  obtain ⟨fib, weq⟩ := triv
  rcases (trunc_fibrations_iff k).1 fib with hP | surj
  · intro b
    obtain ⟨a⟩ := ((trunc_weakEquivalences_iff k).1 weq).2 ⟨b⟩
    exact (hP.false a).elim
  · exact surj

/-- The trivial fibrations of the (−1)-truncated structure are the surjections. -/
theorem trunc_trivialFibrations_iff
    {P Q : Type} (k : P ⟶ Q) : trivialFibrations Type k ↔ Function.Surjective k := by
  constructor
  · exact trunc_surjective_of_trivialFibration k
  · intro surj
    have weq : weakEquivalences Type k := (trunc_weakEquivalences_iff k).2
      ⟨fun ⟨a⟩ ↦ ⟨k a⟩, fun ⟨b⟩ ↦ (surj b).elim fun a _ ↦ ⟨a⟩⟩
    exact ⟨(trunc_fibrations_iff k).2 (Or.inr surj), weq⟩

/-- The (−1)-truncated weak equivalences satisfy two-out-of-three. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem k l hk hl := (trunc_weakEquivalences_iff (k ≫ l)).2 <|
    ((trunc_weakEquivalences_iff k).1 hk).trans ((trunc_weakEquivalences_iff l).1 hl)
  of_postcomp k l hl hkl := (trunc_weakEquivalences_iff k).2 <|
    ((trunc_weakEquivalences_iff (k ≫ l)).1 hkl).trans ((trunc_weakEquivalences_iff l).1 hl).symm
  of_precomp k l hk hkl := (trunc_weakEquivalences_iff l).2 <|
    ((trunc_weakEquivalences_iff k).1 hk).symm.trans ((trunc_weakEquivalences_iff (k ≫ l)).1 hkl)

/-- The (−1)-truncated weak equivalences are stable under retracts. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ k l} ρ hl ↦ by
    obtain ⟨fwd, bwd⟩ := (trunc_weakEquivalences_iff l).1 hl
    refine (trunc_weakEquivalences_iff k).2 ⟨fun ⟨a⟩ ↦ ?_, fun ⟨b⟩ ↦ ?_⟩
    · obtain ⟨c⟩ := fwd ⟨ρ.i.left a⟩
      exact ⟨ρ.r.right c⟩
    · obtain ⟨c⟩ := bwd ⟨ρ.i.right b⟩
      exact ⟨ρ.r.left c⟩⟩

/-- The (−1)-truncated fibrations are stable under retracts. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ l} ρ hl ↦ by
    rcases (trunc_fibrations_iff l).1 hl with hM | honto
    · exact Or.inl ⟨fun a ↦ hM.false (ρ.i.left a)⟩
    · refine Or.inr fun b ↦ ?_
      obtain ⟨c, hc⟩ := honto (ρ.i.right b)
      refine ⟨ρ.r.left c, ?_⟩
      have square := ConcreteCategory.congr_hom ρ.r.w c
      have back := ConcreteCategory.congr_hom ρ.retract_right b
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at square back
      rw [square, hc, back]
      rfl⟩

/-- The (−1)-truncated cofibrations are stable under retracts. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  inferInstanceAs (monomorphisms Type).IsStableUnderRetracts

/-- Trivial cofibrations lift against fibrations (CM4a). -/
theorem trunc_cm4a {P Q M N : Type} (m : P ⟶ Q) (e : M ⟶ N)
    [Cofibration m] [WeakEquivalence m] [Fibration e] : HasLiftingProperty m e := by
  have inj := (trunc_cofibrations_iff m).1 (mem_cofibrations m)
  have inhab := (trunc_weakEquivalences_iff m).1 (mem_weakEquivalences m)
  rcases (trunc_fibrations_iff e).1 (mem_fibrations e) with hM | surj
  · refine ⟨fun {top _} sq ↦ ?_⟩
    -- a point of `Q` would yield one of `P`, and then one of the empty type `M`
    have hQ : IsEmpty Q := by
      refine ⟨fun q ↦ ?_⟩
      obtain ⟨a⟩ := inhab.2 ⟨q⟩
      exact hM.false (top a)
    exact (types_hasLiftingProperty_of_isEmpty m e).sq_hasLift sq
  · exact types_hasLiftingProperty m e inj surj

/-- Cofibrations lift against trivial fibrations (CM4b). -/
theorem trunc_cm4b {P Q M N : Type} (m : P ⟶ Q) (e : M ⟶ N)
    [Cofibration m] [Fibration e] [WeakEquivalence e] : HasLiftingProperty m e := by
  have triv : trivialFibrations Type e := ⟨mem_fibrations e, mem_weakEquivalences e⟩
  have inj := (trunc_cofibrations_iff m).1 (mem_cofibrations m)
  exact types_hasLiftingProperty m e inj ((trunc_trivialFibrations_iff e).1 triv)

/-- Factorization as a trivial cofibration followed by a fibration (CM5a). -/
instance trunc_cm5a : MorphismProperty.HasFactorization
    (trivialCofibrations Type) (fibrations Type) :=
  ⟨fun {P Q} k ↦ by
    refine ⟨⟨P ⊕ (P × Q), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun a ↦ k a) (fun c ↦ c.2)), by ext; rfl,
      ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · rintro ⟨a⟩
      exact ⟨Sum.inl a⟩
    · rintro ⟨a | c⟩
      · exact ⟨a⟩
      · exact ⟨c.1⟩
    · rcases isEmpty_or_nonempty P with hP | hP
      · exact Or.inl ⟨fun s ↦ s.elim (fun a ↦ hP.false a) (fun c ↦ hP.false c.1)⟩
      · exact Or.inr fun b ↦ ⟨Sum.inr (hP.some, b), rfl⟩⟩

/-- Factorization as a cofibration followed by a trivial fibration (CM5b). -/
instance trunc_cm5b : MorphismProperty.HasFactorization
    (cofibrations Type) (trivialFibrations Type) :=
  ⟨fun {P Q} k ↦ ⟨⟨P ⊕ Q, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun a ↦ k a) id), by ext; rfl,
    (trunc_cofibrations_iff _).2 Sum.inl_injective, (trunc_trivialFibrations_iff _).2
      fun b ↦ ⟨Sum.inr b, rfl⟩⟩⟩⟩

/-- The (−1)-truncated model structure on `Type`: cofibrations the injections, weak equivalences
the maps `f : X ⟶ Y` with `Nonempty X ↔ Nonempty Y`, fibrations the surjections and the maps out
of the empty type. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The generating cofibration `∅ ⟶ 1`. -/
def truncI : (PEmpty : Type) ⟶ PUnit :=
  TypeCat.ofHom PEmpty.elim

/-- The generating trivial cofibration `1 ⟶ 2`, picking `false`. -/
def truncJ : (PUnit : Type) ⟶ Bool :=
  TypeCat.ofHom fun _ ↦ false

/-- The maps with the right lifting property against `∅ ⟶ 1` are the surjections. -/
theorem truncI_rlp :
    (ofHoms fun _ : Unit ↦ truncI).rlp = trivialFibrations Type := by
  ext M N e
  rw [rlp_ofHoms_iff_hasLiftingProperty Unit]
  rw [trunc_trivialFibrations_iff]
  constructor
  · intro hlift b
    have sq : CommSq (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ M) truncI e
        (TypeCat.ofHom fun _ ↦ b) :=
      ⟨by ext z; exact z.elim⟩
    have hb := ConcreteCategory.congr_hom sq.fac_right PUnit.unit
    exact ⟨sq.lift PUnit.unit, hb⟩
  · intro surj
    exact types_hasLiftingProperty _ e (fun z ↦ z.elim) surj

/-- The maps with the right lifting property against `1 ⟶ 2` are the fibrations. -/
theorem truncJ_rlp :
    (ofHoms fun _ : Unit ↦ truncJ).rlp = fibrations Type := by
  ext M N e
  rw [rlp_ofHoms_iff_hasLiftingProperty Unit]
  rw [trunc_fibrations_iff]
  constructor
  · intro hlift
    rcases isEmpty_or_nonempty M with hM | hM
    · exact Or.inl hM
    · obtain ⟨a⟩ := hM
      refine Or.inr fun b ↦ ?_
      have sq : CommSq (TypeCat.ofHom fun _ ↦ a : PUnit ⟶ M) truncJ e
          (TypeCat.ofHom fun t ↦ if t then b else e a) :=
        ⟨by ext; rfl⟩
      have hb := ConcreteCategory.congr_hom sq.fac_right true
      exact ⟨sq.lift true, hb⟩
  · rintro (hM | surj)
    · exact ⟨fun {top _} _ ↦ (hM.false (top PUnit.unit)).elim⟩
    · exact types_hasLiftingProperty _ e (fun _ _ _ ↦ rfl) surj

/-- The generating sets of the (−1)-truncated model structure on `Type`: the generating
cofibration `I = {∅ ⟶ 1}` and the generating acyclic cofibration `J = {1 ⟶ 2}`, with `J□` the
fibrations and `I□` the acyclic fibrations (the surjections).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.2.1; Riehl, Verity, Elements of ∞-Category Theory, Example C.1.4.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.3 (the
definition); Antolín-Camarena–Barthel, arXiv:2508.15731, Theorem 4.3, row (inj, surj ∪ inj_∅) (the
model structure). -/
def truncGenerators :
    ModelCategory.Generators.{0} Type where
  ιI := Unit
  A _ := PEmpty
  B _ := PUnit
  i _ := truncI
  ιJ := Unit
  K _ := PUnit
  L _ := Bool
  j _ := truncJ
  rlp_J := truncJ_rlp
  rlp_I := truncI_rlp

/-- A finite type is finitely presentable in `Type`. -/
theorem isFinitelyPresentable_of_finite (S : Type) [Finite S] : IsFinitelyPresentable.{0} S := by
  have hreg : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable

/-- The (−1)-truncated model structure on `Type` is compactly generated: `Type` is complete and
cocomplete, and it is generated by `I = {∅ ⟶ 1}` and `J = {1 ⟶ 2}`, whose domains `∅` and `1`
are finite, hence compact with respect to every set of maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.2.1; Riehl, Verity, Elements of ∞-Category Theory, Example C.1.4.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.3 (the
definition); Antolín-Camarena–Barthel, arXiv:2508.15731, Theorem 4.3, row (inj, surj ∪ inj_∅) (the
model structure). -/
theorem isCompactlyGenerated_truncModelCategory : ModelCategory.IsCompactlyGenerated.{0} Type := by
  refine ⟨inferInstance, inferInstance, ⟨truncGenerators, ?_, ?_⟩⟩
  · exact RecognitionSanity.permitsCompactObjectArgument_of_isFinitelyPresentable _
      fun _ ↦ isFinitelyPresentable_of_finite PEmpty
  · exact RecognitionSanity.permitsCompactObjectArgument_of_isFinitelyPresentable _
      fun _ ↦ isFinitelyPresentable_of_finite PUnit

end TruncatedSet

end CompactlyGenerated.Recognition

end HT.Witnesses.AlgebraicTopology.ModelCategory
