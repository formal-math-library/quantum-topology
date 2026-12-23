import Canon.CobordismLow.Structured.Proofs.Opens.Small
import Canon.CobordismLow.Structured.Proofs.Stage.Piece

/-!
# Bordisms small near each parameter

A bordism with fields is locally small when near each parameter its pullbacks are small.  By the
theorem of small simplices the small bordisms include in these by a weak equivalence at every
index, so the bordisms with one property include in them locally.  The locally small bordisms
contain with a family all its pieces, so the stages of cuts may start from them.

## Main definitions

* `CobordismLow.Opens.locallySmallSub D U`: the locally small bordisms.

## Main results

* `CobordismLow.Opens.isWeakEquivalence_homOfLE_locallySmallSub`: the small simplices.
* `CobordismLow.Opens.isLocal_homOfLE_locallySmallSub`: the locality up to the locally small
  bordisms.
* `CobordismLow.Opens.isHereditary_smallSub`, `isHereditary_locallySmallSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

namespace CobordismLow.Opens

open Local (Sub)

variable {n N : ℕ} {D : FieldType n} {U : Fin (N + 1) → D.Value → Prop}

section Piece

variable {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure D) m k a} {τ : StructuredFamily (fieldStructure D) m' k' b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}

/-- Colourings restrict to pieces. -/
theorem IsColouring.piece {i : ℕ} {c : σ.family.total → Fin (N + 1)} (h : IsColouring D U σ c)
    (hτ : Stage.IsPiece i σ τ u) :
    IsColouring D U τ fun p ↦ c ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ := by
  refine ⟨h.1.comp_continuous ((continuous_subtype_val.fst.prodMk
    (u.continuous.comp continuous_subtype_val.snd)).subtype_mk _), fun p ↦ ?_⟩
  rw [show value τ p = value σ _ from hτ.value_eq p.1 p.2]
  exact h.2 _

end Piece

variable (D U)

/-- The small bordisms contain with a family all its pieces. -/
theorem isHereditary_smallSub (i : ℕ) : Stage.IsHereditary (smallSub D U) i :=
  fun _ _ _ _ _ _ _ hτ ⟨_, hc⟩ ↦ ⟨_, hc.piece hτ⟩

/-- Small bordisms pull back to small bordisms. -/
theorem smallSub_pull {d : Local.Index n} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l, Canon.TopologicalSimplex l'))
    {σ : ((fieldBord D).obj d) _⦋l'⦌} (h : (smallSub D U).Mem σ) :
    (smallSub D U).Mem ((Stage.fieldPullbacks D).pull u σ) :=
  isHereditary_smallSub D U 0 σ _ u (Stage.isPiece_pullField 0 _ u) h

/-- The locally small bordisms: near each parameter the pullbacks are small. -/
noncomputable def locallySmallSub : Sub (fieldBord D) :=
  Local.locallyMarked (Local.subMarking (P := PUnit) (smallSub D U)) (Stage.fieldPullbacks D)

/-- Membership of the locally small bordisms. -/
theorem mem_locallySmallSub_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) :
    (locallySmallSub D U).Mem σ ↔
      ∀ x : Canon.TopologicalSimplex L.unop.len, ∃ O : Set (Canon.TopologicalSimplex L.unop.len),
        IsOpen O ∧ x ∈ O ∧ ∀ {l : ℕ}
          (u : C(Canon.TopologicalSimplex l, Canon.TopologicalSimplex L.unop.len)),
            range u ⊆ O → (smallSub D U).Mem ((Stage.fieldPullbacks D).pull u σ) :=
  forall_congr' fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩

/-- Small bordisms are locally small. -/
theorem smallSub_le_locallySmallSub : smallSub D U ≤ locallySmallSub D U :=
  fun _ _ _ h ↦ Local.le_locallyMarked (Local.subMarking (P := PUnit) (smallSub D U))
    (Stage.fieldPullbacks D) (fun u _ _ h ↦ smallSub_pull D U u h) (S := PUnit.unit) h

/-- The bordisms with one of the properties are locally small. -/
theorem iUnion_valueSub_le_locallySmallSub :
    Sub.iUnion (fun i ↦ valueSub D (U i)) ≤ locallySmallSub D U :=
  (iUnion_valueSub_le_smallSub D U).trans (smallSub_le_locallySmallSub D U)

/-- The locally small bordisms contain with a family all its pieces. -/
theorem isHereditary_locallySmallSub (i : ℕ) :
    Stage.IsHereditary (locallySmallSub D U) i := by
  intro d d' L L' σ τ c hτ hσ
  rw [mem_locallySmallSub_iff] at hσ ⊢
  intro x
  obtain ⟨O, hO, hx, h⟩ := hσ (c x)
  refine ⟨c ⁻¹' O, hO.preimage c.continuous, hx, fun {l} u hu ↦ ?_⟩
  refine isHereditary_smallSub D U i _ _ _ (hτ.pullField (e := ⦋l⦌) u) (h (c.comp u) ?_)
  rintro _ ⟨y, rfl⟩
  exact hu ⟨y, rfl⟩

/-- **Small simplices.** The small bordisms include in the locally small ones by a weak
equivalence at every index. -/
theorem isWeakEquivalence_homOfLE_locallySmallSub (d : Local.Index n) :
    Canon.IsWeakEquivalence ((Sub.homOfLE (smallSub_le_locallySmallSub D U)).app d) := by
  let M := ((locallySmallSub D U).set d : SSet.{0})
  let A : SSet.Subcomplex M := ((smallSub D U).set d).preimage ((locallySmallSub D U).set d).ι
  let g : (smallSub D U).toDiagram.obj d ⟶ (A : SSet.{0}) :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨z.1, smallSub_le_locallySmallSub D U z.1 z.2⟩, z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso g := ⟨⟨
    { app := fun _ ↦ ↾fun z ↦ ⟨z.1.1, z.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have hA : Canon.IsWeakEquivalence A.ι := by
    refine Canon.AffinePullback.isWeakEquivalence_of_openCover (Z := M)
      (fun u σ ↦ ⟨(Stage.fieldPullbacks D).pull u σ.1, Local.IsLocallyMarked.pull _ _ σ.2 u⟩)
      (fun α σ ↦ Subtype.ext ((Stage.fieldPullbacks D).pull_map α σ.1))
      (fun v u σ ↦ Subtype.ext ((Stage.fieldPullbacks D).pull_pull v u σ.1))
      (fun u σ hσ ↦ smallSub_pull D U u hσ) fun l σ ↦ ?_
    choose O hO hx hu using (mem_locallySmallSub_iff D U σ.1).1 σ.2
    exact ⟨Canon.TopologicalSimplex l, O, hO, fun x ↦ ⟨x, hx x⟩, fun _ u x h ↦ hu x u h⟩
  have e : (Sub.homOfLE (smallSub_le_locallySmallSub D U)).app d = g ≫ A.ι :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso g).comp hA

/-- **The stage before the cuts.** The bordisms with one of the properties include locally in the
locally small bordisms. -/
theorem isLocal_homOfLE_locallySmallSub (hU : ∀ i L x, U i x → U i (D.map L x)) :
    Local.IsLocal (Sub.homOfLE (iUnion_valueSub_le_locallySmallSub D U)) :=
  Sub.homOfLE_comp (iUnion_valueSub_le_smallSub D U) (smallSub_le_locallySmallSub D U) ▸
    (isLocal_homOfLE_smallSub D U hU).comp (Local.isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1
        (isWeakEquivalence_homOfLE_locallySmallSub D U d))

end CobordismLow.Opens
