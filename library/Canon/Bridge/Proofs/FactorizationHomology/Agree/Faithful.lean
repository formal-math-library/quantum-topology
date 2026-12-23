import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.UniversalDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamiliesSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.HomSpaceKan

/-!
# Discs and opens of a manifold fully inside discs and families

For a framed manifold in `ℝ^N × ℝ^n` the functor to discs and families is injective on objects
and bijective on mapping spaces. So the coherent nerve of discs and opens is a quasicategory, its
simplices on families of discs are little discs, and it maps injectively to discs and families.

## Main results

* `Canon.DiscsAndOpens.isFullyFaithfulOn_familiesFunctor_true`
* `Canon.DiscsAndOpens.quasicategory_nerve`
* `Canon.DiscsAndOpens.exists_inclDiscs`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

namespace Canon

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}

namespace FramedSubmanifold

variable {U V : TopologicalSpace.Opens M.carrier}

/-- An open subset whose member is an open part of that of another lies in it. -/
theorem le_of_isOpenPart (h : (M.openMember U).IsOpenPart (𝟙 _) (M.openMember V)) : U ≤ V := by
  intro q hq
  let p : Bordism.Point n 0 := (Bordism.inclLinear n N q.1, Bordism.point₀)
  have hp : p ∈ M.overPoint U := ⟨q.1, ⟨q, hq, rfl⟩, rfl⟩
  have hp' : (p.1, TopologicalSimplex.map (𝟙 (SimplexCategory.mk 0)) p.2) ∈ M.overPoint V :=
    h.mem hp
  have e : M.underPoint V ⟨_, hp'⟩ = q := underPoint_inclLinear rfl
  exact e ▸ M.underPoint_mem V ⟨_, hp'⟩

/-- The members of open subsets determine them. -/
theorem openMember_injective :
    Function.Injective (M.openMember : TopologicalSpace.Opens M.carrier → _) := fun _ _ h ↦
  le_antisymm (le_of_isOpenPart (h ▸ openMember_isOpenPart le_rfl))
    (le_of_isOpenPart (h.symm ▸ openMember_isOpenPart le_rfl))

/-- Open subsets with disjoint members are disjoint. -/
theorem disjoint_of_openMember
    (h : Disjoint (M.openMember U).carrier (M.openMember V).carrier) : Disjoint U V :=
  TopologicalSpace.Opens.coe_disjoint.1 (Set.disjoint_left.2 fun q hq hq' ↦
    have hp : ((Bordism.inclLinear n N q.1, Bordism.point₀) : Bordism.Point n 0) ∈ M.overPoint U :=
      ⟨q.1, ⟨q, hq, rfl⟩, rfl⟩
    Set.disjoint_left.1 h hp ⟨q.1, ⟨q, hq', rfl⟩, rfl⟩)

end FramedSubmanifold

namespace OpenTuple

/-- Tuples of open subsets are determined by their tuples of members. -/
theorem familyTuple_injective :
    Function.Injective (familyTuple : OpenTuple M.carrier → FamilyTuple n) := by
  rintro ⟨i, U⟩ ⟨j, V⟩ h
  obtain rfl : i = j := congrArg FamilyTuple.index h
  refine congrArg (OpenTuple.mk i) (funext fun a ↦ FramedSubmanifold.openMember_injective ?_)
  simp only [familyTuple, FamilyTuple.mk.injEq, heq_eq_eq, true_and] at h
  exact congrFun h a

end OpenTuple

namespace DiscsAndOpens

/-- The functor to discs and families is fully faithful. -/
theorem isFullyFaithfulOn_familiesFunctor_true :
    coherentNerve.IsFullyFaithfulOn (familiesFunctor M) fun _ ↦ True where
  inj {X Y} _ _ h := by
    rcases X with X | X <;> rcases Y with Y | Y
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (OpenTuple.familyTuple_injective (Sum.inr.inj h))
  bijective {X Y} _ _ L := by
    rcases X with X | X <;> rcases Y with Y | Y
    · refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
      · cases f with | discs f => cases g with | discs g => cases h; rfl
      · cases g with | discs g => exact ⟨.discs g, rfl⟩
    · refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
      · cases f with | embedding d => cases g with | embedding e =>
          exact congrArg _ (DiscsInOpens.toMembers_injective
            (DiscsAndFamiliesHom.embedding.inj h))
      · cases g with | embedding e =>
          obtain ⟨d, rfl⟩ := DiscsInOpens.membersEquiv.surjective e
          exact ⟨.embedding d, rfl⟩
    · exact ⟨fun f ↦ (nomatch f), fun g ↦ (nomatch g)⟩
    · refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
      · cases f with | opens φ => cases g with | opens ψ =>
          exact congrArg _ (Subtype.ext
            (congrArg FamilyTuple.Hom.map (DiscsAndFamiliesHom.families.inj h) :))
      · cases g with | families φ =>
          obtain ⟨s, f, ho, hd⟩ := φ
          obtain rfl : s = 𝟙 _ := Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
          exact ⟨.opens ⟨f, fun i j e ↦ FramedSubmanifold.le_of_isOpenPart (ho i j e),
            fun i i' j hne e e' ↦ FramedSubmanifold.disjoint_of_openMember (hd i i' j hne e e')⟩,
            rfl⟩

/-- The spaces of maps of discs and opens of the manifold are Kan complexes. -/
theorem kanComplex_hom (X Y : ForgetEnrichment SSet.{0} (DiscsAndOpens M)) :
    SSet.KanComplex (X ⟶[SSet.{0}] Y) := by
  let φ := (familiesFunctor M).map X Y
  have : ∀ L, IsIso (φ.app L) := fun L ↦ (isIso_iff_bijective _).2
    (isFullyFaithfulOn_familiesFunctor_true.bijective trivial trivial L)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  have : Fibration (terminal.from
      ((familiesFunctor M).obj X ⟶[SSet.{0}] (familiesFunctor M).obj Y)) :=
    (isFibrant_iff _).1 (DiscsAndFamilies.kanComplex_homSpace _ _)
  rw [SSet.KanComplex, isFibrant_iff, ← terminal.comp_from φ]
  infer_instance

/-- The coherent nerve of discs and opens of the manifold is a quasicategory. -/
instance quasicategory_nerve : SSet.Quasicategory (nerve M) := by
  have : ∀ X Y : ForgetEnrichment SSet.{0} (DiscsAndOpens M),
      SSet.KanComplex (X ⟶[SSet.{0}] Y) := kanComplex_hom
  exact CategoryTheory.SimplicialNerve.quasicategory

/-- The map to discs and families is injective. -/
theorem toFamilies_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((toFamilies M).app m) := fun _ _ h ↦
  isFullyFaithfulOn_familiesFunctor_true.isFaithfulOn.ofFunctor_injOn
    (fun _ ↦ trivial) (fun _ ↦ trivial) h

/-- A simplex all of whose vertices become families of discs lies among little discs. -/
theorem exists_inclDiscs {m : SimplexCategoryᵒᵖ} (σ : (nerve M).obj m)
    (h : ∀ i : Fin (m.unop.len + 1),
      DiscsAndFamilies.IsDiscs (coherentNerve.objAt ((toFamilies M).app m σ) ⟨⟨i⟩⟩)) :
    ∃ w, (inclDiscs M).app m w = σ := by
  obtain ⟨w, hw⟩ := DiscsAndFamilies.exists_inclDiscs _ h
  exact ⟨w, toFamilies_injective m hw⟩

end DiscsAndOpens

end Canon
