import Canon.AlgebraicTopology.Spectrum.Symmetric.PositiveModel

universe v u v₁ u₁

open CategoryTheory Limits HomotopicalAlgebra Opposite Simplicial

namespace SymmetricSequence.Sanity

/-- The empty symmetric set. -/
def positiveEmptySeq : SymmetricSequence (Type) := (Functor.const _).obj PEmpty

/-- The unique map `∅ → Σ(k, −)` of symmetric sets. -/
def emptyToRep (k : ℕ) : positiveEmptySeq ⟶ coyoneda.obj (op (⟨k⟩ : PermutationCategory)) where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- `∅ → Σ(k, n)` is a bijection for `n ≠ k`, as `Σ(k, n) = ∅`. -/
theorem isIso_emptyToRep_app {k n : ℕ} (h : n ≠ k) : IsIso ((emptyToRep k).app ⟨n⟩) := by
  rw [isIso_iff_bijective]
  refine ⟨fun x => PEmpty.elim x, fun e => ?_⟩
  exact absurd (Fin.equiv_iff_eq.mp ⟨(e : Fin k ≃ Fin n)⟩).symm h

/-- `∅ → Σ(k, k)` is not a bijection, as `Σ(k, k) = Σₖ ∋ id`. -/
theorem not_isIso_emptyToRep_app (k : ℕ) : ¬ IsIso ((emptyToRep k).app ⟨k⟩) := fun h => by
  obtain ⟨x, -⟩ := ((isIso_iff_bijective _).mp h).2 (Equiv.refl (Fin k))
  exact PEmpty.elim x

/-- A map of symmetric sequences that is an isomorphism at every level is one. -/
theorem isIso_of_app {D : Type u} [Category.{v} D] {X Y : SymmetricSequence D} (f : X ⟶ Y)
    (h : ∀ n : ℕ, IsIso (f.app ⟨n⟩)) : IsIso f :=
  (NatTrans.isIso_iff_isIso_app f).2 fun X => h X.len

/-- A map with the left lifting property against itself is an isomorphism. -/
theorem isIso_of_llp_self {D : Type u} [Category.{v} D] {T : MorphismProperty D} {A B : D}
    (f : A ⟶ B) (hf : T.llp f) (hT : T f) : IsIso f := by
  have := hf f hT
  let sq : CommSq (𝟙 A) f f (𝟙 B) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- Every map has the left lifting property against a class of isomorphisms. -/
theorem llp_of_le_isomorphisms {D : Type u} [Category.{v} D] {T : MorphismProperty D}
    (hT : T ≤ MorphismProperty.isomorphisms D) {A B : D} (f : A ⟶ B) : T.llp f :=
  fun _ _ g hg => by have : IsIso g := hT _ hg; infer_instance

/-- Isomorphisms as the weak equivalences of `C`. -/
@[instance_reducible]
def isoWeakEquivalences (D : Type u) [Category.{v} D] : CategoryWithWeakEquivalences D :=
  ⟨MorphismProperty.isomorphisms D⟩

/-- Isomorphisms as the fibrations of `C`. -/
@[instance_reducible]
def isoFibrations (D : Type u) [Category.{v} D] : CategoryWithFibrations D :=
  ⟨MorphismProperty.isomorphisms D⟩

/-- All maps as the weak equivalences of `C`. -/
@[instance_reducible]
def topWeakEquivalences (D : Type u) [Category.{v} D] : CategoryWithWeakEquivalences D := ⟨⊤⟩

/-- All maps as the fibrations of `C`. -/
@[instance_reducible]
def topFibrations (D : Type u) [Category.{v} D] : CategoryWithFibrations D := ⟨⊤⟩

section IsoTop

attribute [local instance] isoWeakEquivalences topFibrations

/-- Degenerate (level `0` excluded): `∅ → Σ(0, −)`, a bijection in every level `n > 0` but not
in level `0`, is a positive level equivalence (weak equivalences the bijections). -/
theorem positiveLevelEquivalences_emptyToRep_zero :
    positiveLevelEquivalences (Type) (emptyToRep 0) :=
  fun n => isIso_emptyToRep_app n.2.ne'

/-- Non-instance: `∅ → Σ(1, −)` is not a positive level equivalence (it fails at level `1`). -/
theorem not_positiveLevelEquivalences_emptyToRep_one :
    ¬ positiveLevelEquivalences (Type) (emptyToRep 1) :=
  fun h => not_isIso_emptyToRep_app 1 (h ⟨1, Nat.one_pos⟩)

/-- Characterisation: `∅ → Σ(1, −)` (a bijection at level `0`, every map being a projective
cofibration when the level acyclic fibrations are the isomorphisms) is a positive projective
cofibration. -/
theorem positiveProjectiveCofibrations_emptyToRep_one :
    positiveProjectiveCofibrations (𝟭 (SymmetricSequence (Type))) (emptyToRep 1) :=
  ⟨llp_of_le_isomorphisms (fun _ _ g hg => isIso_of_app g fun n => hg.2 n) _,
    isIso_emptyToRep_app Nat.zero_ne_one⟩

/-- Non-instance: `∅ → Σ(0, −)`, a projective cofibration, is not a positive one: `f₀` is not an
isomorphism. -/
theorem not_positiveProjectiveCofibrations_emptyToRep_zero :
    ¬ positiveProjectiveCofibrations (𝟭 (SymmetricSequence (Type))) (emptyToRep 0) :=
  fun h => not_isIso_emptyToRep_app 0 h.2

/-- Non-instance: `∅ → Σ(1, −)` is a positive projective cofibration but not a positive level
acyclic one (it is not a positive level equivalence). -/
theorem not_positiveProjectiveLevelAcyclicCofibrations_emptyToRep_one :
    ¬ positiveProjectiveLevelAcyclicCofibrations (𝟭 (SymmetricSequence (Type))) (emptyToRep 1) :=
  fun h => not_positiveLevelEquivalences_emptyToRep_one h.2

/-- Non-instance: `∅ → Σ(0, −)` is a projective cofibration and a positive level equivalence,
but not a positive level acyclic cofibration (`f₀` is not an isomorphism). -/
theorem not_positiveProjectiveLevelAcyclicCofibrations_emptyToRep_zero :
    ¬ positiveProjectiveLevelAcyclicCofibrations (𝟭 (SymmetricSequence (Type))) (emptyToRep 0) :=
  fun h => not_isIso_emptyToRep_app 0 h.1.2

end IsoTop

section TopIso

attribute [local instance] topWeakEquivalences isoFibrations

/-- Degenerate (level `0` excluded): `∅ → Σ(0, −)` is a positive level fibration (fibrations the
bijections). -/
theorem positiveLevelFibrations_emptyToRep_zero :
    positiveLevelFibrations (Type) (emptyToRep 0) :=
  fun n => isIso_emptyToRep_app n.2.ne'

/-- Non-instance: `∅ → Σ(1, −)` is not a positive level fibration (fibrations the bijections,
every map a weak equivalence): level `1` is tested, and against the fibrations. -/
theorem not_positiveLevelFibrations_emptyToRep_one :
    ¬ positiveLevelFibrations (Type) (emptyToRep 1) :=
  fun h => not_isIso_emptyToRep_app 1 (h ⟨1, Nat.one_pos⟩)

end TopIso

section TopTop

attribute [local instance] topWeakEquivalences topFibrations

/-- Non-instance: when every map is a weak equivalence and a fibration, the projective
cofibrations are the isomorphisms, so `∅ → Σ(1, −)`, an isomorphism at level `0`, is not a
positive projective cofibration. -/
theorem not_positiveProjectiveCofibrations_emptyToRep_one :
    ¬ positiveProjectiveCofibrations (𝟭 (SymmetricSequence (Type))) (emptyToRep 1) := fun h => by
  have := isIso_of_llp_self _ h.1 ⟨fun _ => MorphismProperty.top_apply _,
    fun _ => MorphismProperty.top_apply _⟩
  exact not_isIso_emptyToRep_app 1 inferInstance

end TopTop

section Abstract

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C]
  [CategoryWithFibrations C]

omit [CategoryWithFibrations C] in
/-- Characterisation: a positive level equivalence whose level `0` is a weak equivalence is a
level equivalence. -/
theorem levelEquivalences_of_positiveLevelEquivalences {X Y : SymmetricSequence C} {f : X ⟶ Y}
    (hf : positiveLevelEquivalences C f) (h₀ : weakEquivalences C (f.app ⟨0⟩)) :
    levelEquivalences C (weakEquivalences C) f := by
  rintro ⟨_ | n⟩
  · exact h₀
  · exact hf ⟨n + 1, n.succ_pos⟩

/-- Characterisation: when isomorphisms are weak equivalences, a positive projective level acyclic
cofibration is a weak equivalence at EVERY level, level `0` included. -/
theorem positiveProjectiveLevelAcyclicCofibrations.weakEquivalences_app
    (hW : MorphismProperty.isomorphisms C ≤ weakEquivalences C) {Sp : Type u₁} [Category.{v₁} Sp]
    (U : Sp ⥤ SymmetricSequence C) {X Y : Sp} {f : X ⟶ Y}
    (hf : positiveProjectiveLevelAcyclicCofibrations U f) (n : ℕ) :
    weakEquivalences C ((U ⋙ eval C n).map f) := by
  cases n with
  | zero => exact hW _ hf.1.2
  | succ n => exact hf.2 ⟨n + 1, n.succ_pos⟩

variable [HasTerminal C] [HasPullbacks C]
  [∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), HasLimitsOfShape (SingleObj H) C]
  [SimplicialCategory C]

/-- Agreement: `f` is a positive strict fibration iff every `fₙ`, `n > 0`, is a fibration of the
mixed model structure `Action.MixedModel C (Equiv.Perm (Fin n)) (E n)` on `Σₙ C` (and nothing is
asked at level `0`). -/
theorem positiveStrictFibrations_iff_mixedModel (E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n)))
    {X Y : SymmetricSequence C} (f : X ⟶ Y) :
    positiveStrictFibrations C E f ↔ ∀ n, 0 < n →
      fibrations (Action.MixedModel C (Equiv.Perm (Fin n)) (E n)) ((levelAction C n).map f) :=
  Iff.rfl

/-- Characterisation: a positive strict fibration is a positive level fibration (take `H = ⊥`,
whose fixed points are `Xₙ`), when fibrations are closed under isomorphism. -/
theorem positiveStrictFibrations.positiveLevelFibrations [(fibrations C).RespectsIso]
    {E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))} {X Y : SymmetricSequence C} {f : X ⟶ Y}
    (hf : positiveStrictFibrations C E f) : positiveLevelFibrations C f := fun ⟨n, hn⟩ => by
  have hI : IsInitial (SingleObj.star (⊥ : Subgroup (Equiv.Perm (Fin n)))) :=
    IsInitial.ofUniqueHom (fun _ => 𝟙 _)
      (fun _ _ => Subsingleton.elim (α := (⊥ : Subgroup (Equiv.Perm (Fin n)))) _ _)
  refine ((fibrations C).arrow_mk_iso_iff ?_).1 ((hf n hn).1 ⊥)
  have hX := isIso_π_of_isInitial hI ((Action.fixedPointDiagram C ⊥).obj ((levelAction C n).obj X))
  have hY := isIso_π_of_isInitial hI ((Action.fixedPointDiagram C ⊥).obj ((levelAction C n).obj Y))
  exact Arrow.isoMk (@asIso _ _ _ _ _ hX) (@asIso _ _ _ _ _ hY)
    (limMap_π ((Action.fixedPointDiagram C ⊥).map ((levelAction C n).map f))
      (SingleObj.star _)).symm

/-- Characterisation: when isomorphisms are weak equivalences, a positive flat level acyclic
cofibration is a weak equivalence at EVERY level, level `0` included. -/
theorem positiveFlatLevelAcyclicCofibrations.weakEquivalences_app
    (hW : MorphismProperty.isomorphisms C ≤ weakEquivalences C) {Sp : Type u₁} [Category.{v₁} Sp]
    (U : Sp ⥤ SymmetricSequence C) (E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n)))
    {X Y : Sp} {f : X ⟶ Y} (hf : positiveFlatLevelAcyclicCofibrations U E f) (n : ℕ) :
    weakEquivalences C ((U ⋙ eval C n).map f) := by
  cases n with
  | zero => exact hW _ hf.1.2
  | succ n => exact hf.2 ⟨n + 1, n.succ_pos⟩

end Abstract

/-- `∅ → Σ(k, −)` as a map of symmetric sequences of (constant) simplicial sets. -/
def sEmptyToRep (k : ℕ) : SymmetricSequence SSet.{0} :=
  coyoneda.obj (op (⟨k⟩ : PermutationCategory)) ⋙ SimplicialObject.const (Type)

/-- The map `∅ → Σ(k, −)` of symmetric sequences of constant simplicial sets. -/
def sEmptyMap (k : ℕ) :
    (positiveEmptySeq ⋙ SimplicialObject.const (Type) : SymmetricSequence SSet.{0}) ⟶ sEmptyToRep k :=
  Functor.whiskerRight (emptyToRep k) (SimplicialObject.const (Type))

/-- The constant simplicial set functor reflects isomorphisms. -/
theorem isIso_of_isIso_const_map {A B : Type} (g : A ⟶ B)
    (h : IsIso ((SimplicialObject.const (Type)).map g)) : IsIso g :=
  NatIso.isIso_app_of_isIso ((SimplicialObject.const (Type)).map g) (op ⦋0⦌)

/-- `∅ → Σ(k, n)` of constant simplicial sets is an isomorphism for `n ≠ k`. -/
theorem isIso_sEmptyMap_app {k n : ℕ} (h : n ≠ k) : IsIso ((sEmptyMap k).app ⟨n⟩) :=
  have := isIso_emptyToRep_app h
  Functor.map_isIso (SimplicialObject.const (Type)) ((emptyToRep k).app ⟨n⟩)

/-- `∅ → Σ(k, k)` of constant simplicial sets is not an isomorphism. -/
theorem not_isIso_sEmptyMap_app (k : ℕ) : ¬ IsIso ((sEmptyMap k).app ⟨k⟩) := fun h =>
  not_isIso_emptyToRep_app k (isIso_of_isIso_const_map _ h)

section SSetIsoTop

attribute [local instance] isoWeakEquivalences topFibrations

/-- Characterisation: with weak equivalences the isomorphisms every map is a flat cofibration,
and `∅ → Σ(1, −)` (an isomorphism at level `0`) is a positive flat cofibration, for every `E`. -/
theorem positiveFlatCofibrations_sEmptyMap_one (E : ∀ n : ℕ, Action SSet.{0} (Equiv.Perm (Fin n))) :
    positiveFlatCofibrations (𝟭 (SymmetricSequence SSet.{0})) E (sEmptyMap 1) :=
  ⟨llp_of_le_isomorphisms (fun _ _ g hg => isIso_of_app g fun n => hg.2 n) _,
    isIso_sEmptyMap_app Nat.zero_ne_one⟩

/-- Non-instance: `∅ → Σ(0, −)`, a flat cofibration, is not a positive flat cofibration: `f₀` is
not an isomorphism. -/
theorem not_positiveFlatCofibrations_sEmptyMap_zero
    (E : ∀ n : ℕ, Action SSet.{0} (Equiv.Perm (Fin n))) :
    ¬ positiveFlatCofibrations (𝟭 (SymmetricSequence SSet.{0})) E (sEmptyMap 0) :=
  fun h => not_isIso_sEmptyMap_app 0 h.2

/-- Non-instance: `∅ → Σ(1, −)` is a positive flat cofibration but not a positive flat level
acyclic cofibration: it is not a weak equivalence (isomorphism) at level `1`. -/
theorem not_positiveFlatLevelAcyclicCofibrations_sEmptyMap_one
    (E : ∀ n : ℕ, Action SSet.{0} (Equiv.Perm (Fin n))) :
    ¬ positiveFlatLevelAcyclicCofibrations (𝟭 (SymmetricSequence SSet.{0})) E (sEmptyMap 1) :=
  fun h => not_isIso_sEmptyMap_app 1 (h.2 ⟨1, Nat.one_pos⟩)

end SSetIsoTop

section SSetTopIso

attribute [local instance] topWeakEquivalences isoFibrations

/-- Non-instance: with fibrations the isomorphisms, `∅ → Σ(1, −)` of constant simplicial sets is
not a positive strict fibration, for any `E`: its level `1` is not a fibration. -/
theorem not_positiveStrictFibrations_sEmptyMap_one
    (E : ∀ n : ℕ, Action SSet.{0} (Equiv.Perm (Fin n))) :
    ¬ positiveStrictFibrations SSet.{0} E (sEmptyMap 1) := fun h =>
  have : (fibrations SSet.{0}).RespectsIso := MorphismProperty.RespectsIso.isomorphisms _
  not_isIso_sEmptyMap_app 1 (positiveStrictFibrations.positiveLevelFibrations h ⟨1, Nat.one_pos⟩)

end SSetTopIso

end SymmetricSequence.Sanity
