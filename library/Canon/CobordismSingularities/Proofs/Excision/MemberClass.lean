import Canon.CobordismSingularities.Proofs.Excision.BandRestrict

/-!
# Classes cut down by a condition on members, and classes pulled back along maps of values

A condition on members kept by restrictions, for instance that the band of a member consists of
products with the links, cuts a class of families for excision down to such a class.  So does
pulling a class back along a map of values, for instance the one which forgets the band.

## Main definitions

* `CobordismSingularities.Excision.IsMemberInvariant Q`, `memberSub Q hQ`.

## Main results

* `CobordismSingularities.Excision.IsExcisionClass.memberInter`: the first operation.
* `CobordismSingularities.Excision.IsExcisionClass.valuePreimage`: the second.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord fieldBordMap)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n : ℕ} {D E : FieldType n}
  {Q : ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄, StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop}

/-- A condition on members is invariant when it survives restrictions of members. -/
def IsMemberInvariant
    (Q : ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄, StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop) : Prop :=
  ∀ {m m' : ℕ} {k k' : Fin n → ℕ} {y : StructuredFamily (fieldStructure D) m k ⦋0⦌}
    {y' : StructuredFamily (fieldStructure D) m' k' ⦋0⦌} {φ : Fin m → Option (Fin m')},
    IsPartRestriction y y' (ContinuousMap.id _) φ → Q y → Q y'

/-- An invariant condition which all members of a family satisfy holds for those of any of its
restrictions. -/
theorem IsMemberInvariant.restrict (hQ : IsMemberInvariant Q) {m m' : ℕ} {k k' : Fin n → ℕ}
    {a b : SimplexCategory} {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)} {φ : Fin m → Option (Fin m')}
    (h : IsPartRestriction σ τ c φ) (hσ : ∀ s, Q (atParam σ s)) (s) : Q (atParam τ s) :=
  hQ (h.atParam s) (hσ (c s))

/-- The families all of whose members satisfy an invariant condition. -/
def memberSub (hQ : IsMemberInvariant Q) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem (fun {_ _} x ↦ ∀ s, Q (atParam (x : StructuredFamily (fieldStructure D) _ _ _) s))
    (fun f x h ↦ hQ.restrict (isPartRestriction_simplicial f x) h)
    fun {_ _} u {_} x h ↦
      let ⟨_, _, hr⟩ := exists_isPartRestriction_app u x
      hQ.restrict hr h

/-- Membership says the condition of every member. -/
theorem mem_memberSub {hQ : IsMemberInvariant Q} {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord D).obj d).obj L} : (memberSub hQ).Mem x ↔
      ∀ s, Q (atParam (x : StructuredFamily (fieldStructure D) _ _ _) s) :=
  Iff.rfl

variable {Z : Local.Sub (fieldBord D)}

/-- **A condition on members.** The members of a class for excision all of whose members at
single parameters satisfy an invariant condition form such a class. -/
theorem IsExcisionClass.memberInter (hZ : IsExcisionClass Z) (hQ : IsMemberInvariant Q) :
    IsExcisionClass (Local.Sub.inter (memberSub hQ) Z) where
  pull u _ h := ⟨mem_memberSub.2 (hQ.restrict (isPartRestriction_pullField _ u)
    (mem_memberSub.1 h.1)), hZ.pull u h.2⟩
  trim r _ h := ⟨mem_memberSub.2 (hQ.restrict (isPartRestriction_trim r _) (mem_memberSub.1 h.1)),
    hZ.trim r h.2⟩
  insert h hσ :=
    ⟨mem_memberSub.2 (hQ.restrict (isPartRestriction_insertFam h) (mem_memberSub.1 hσ.1)),
      hZ.insert h hσ.2⟩
  local_parameter x h := by
    refine ⟨mem_memberSub.2 fun s ↦ ?_, hZ.local_parameter x fun s ↦
      let ⟨O, hO, hs, hu⟩ := h s; ⟨O, hO, hs, fun u hu' ↦ (hu u hu').2⟩⟩
    obtain ⟨O, -, hs, hu⟩ := h s
    exact mem_memberSub.1 (hu (ContinuousMap.const (TopologicalSimplex 0) s)
      (by rintro _ ⟨_, rfl⟩; exact hs)).1 (stdSimplex.vertex 0)
  horn {d l} ρ x h := by
    refine ⟨mem_memberSub.2 fun s ↦ ?_, hZ.horn ρ x fun s ↦ let ⟨j, hj, ht⟩ := h s; ⟨j, hj.2, ht⟩⟩
    obtain ⟨j, hj, t, ht⟩ := h s
    have h₁ : ((memberSub hQ).Mem ((Stage.fieldPullbacks D).pull
        (TopologicalSimplex.map (SimplexCategory.δ j)) x)) := by
      rw [(Stage.fieldPullbacks D).pull_map]; exact hj.1
    have h₂ := mem_memberSub.1 h₁ t
    show Q (atParam (x : StructuredFamily (fieldStructure D) _ _ ⦋l + 1⦌) (ρ s))
    rw [ht]
    exact h₂

variable {v : C(D.Value, E.Value)} {hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x)}

/-- A valid chain of cuts stays valid for the whole diagram when values are mapped. -/
theorem validMarking_fieldBordMap {Y : Local.Sub (fieldBord D)} {i : Fin n} {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord D).obj d).obj L} {T : Cuts.CutChain}
    (h : (Stage.validMarking Y i).Holds σ T) :
    (Stage.validMarking (Local.Sub.full (fieldBord E)) i).Holds
      (((fieldBordMap v hv).app d).app L σ) T :=
  ⟨h.placed, h.regular, fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩

/-- **Maps of values.** A class for excision pulled back along a map of values is one. -/
theorem IsExcisionClass.valuePreimage {Z : Local.Sub (fieldBord E)} (hZ : IsExcisionClass Z) :
    IsExcisionClass (Z.preimage (fieldBordMap v hv)) where
  pull u _ h := hZ.pull u h
  trim r _ h := hZ.trim r h
  insert h hσ := hZ.insert (validMarking_fieldBordMap h) hσ
  local_parameter _ h := hZ.local_parameter _ h
  horn {d _} ρ x h := hZ.horn ρ (((fieldBordMap v hv).app d).app _ x) fun s ↦
    let ⟨j, hj, ht⟩ := h s
    ⟨j, hj, ht⟩

end CobordismSingularities.Excision
