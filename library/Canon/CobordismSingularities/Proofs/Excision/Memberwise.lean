import Canon.CobordismSingularities.Proofs.Excision.BandRestrict

/-!
# Classes kept by restrictions and conditions on members

A banded class which is kept by restrictions of families part by part is a class for excision.
Banded classes and classes kept by restrictions are closed under intersections.  A class given by a
condition on members which survives restrictions of members is of both kinds: for instance a
condition on each point and its value.

## Main definitions

* `CobordismSingularities.Excision.IsRestrictionClosed Z`, `IsMemberwise Z`.

## Main results

* `CobordismSingularities.Excision.IsExcisionClass.of_banded`.
* `IsBandedClass.inter`, `IsRestrictionClosed.inter`.
* `IsMemberwise.isBandedClass`, `IsMemberwise.isRestrictionClosed`, `IsMemberwise.of_forall`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value fieldBordMap mapValue)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n : ℕ} {D E : FieldType n}

/-- A class is kept by restrictions of families part by part. -/
def IsRestrictionClosed (Z : Local.Sub (fieldBord D)) : Prop :=
  ∀ {d d' : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (σ : ((fieldBord D).obj d).obj L)
    (τ : ((fieldBord D).obj d').obj L')
    (c : C(TopologicalSimplex L'.unop.len, TopologicalSimplex L.unop.len))
    (φ : Fin d.1 → Option (Fin d'.1)),
    IsPartRestriction (σ : StructuredFamily (fieldStructure D) _ _ _)
      (τ : StructuredFamily (fieldStructure D) _ _ _) c φ → Z.Mem σ → Z.Mem τ

/-- A class is given by a condition on members which survives restrictions of members. -/
def IsMemberwise (Z : Local.Sub (fieldBord D)) : Prop :=
  ∃ Q : ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄, StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop,
    (∀ {m m' : ℕ} {k k' : Fin n → ℕ} {y : StructuredFamily (fieldStructure D) m k ⦋0⦌}
      {y' : StructuredFamily (fieldStructure D) m' k' ⦋0⦌} {φ : Fin m → Option (Fin m')},
      IsPartRestriction y y' (ContinuousMap.id _) φ → Q y → Q y') ∧
    ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord D).obj d).obj L),
      Z.Mem x ↔ ∀ s, Q (atParam (x : StructuredFamily (fieldStructure D) _ _ _) s)

variable {Z Z' : Local.Sub (fieldBord D)}

/-- **A banded class kept by restrictions is a class for excision.** -/
theorem IsExcisionClass.of_banded (hb : IsBandedClass Z) (hr : IsRestrictionClosed Z) :
    IsExcisionClass Z where
  pull u _ hx := hb.pull u hx
  trim r _ h := hr _ _ _ _ (isPartRestriction_trim r _) h
  insert h hσ := hr _ _ _ _ (isPartRestriction_insertFam h) hσ
  local_parameter := hb.localParameter
  horn ρ x h := hb.horn ρ x h

/-- Intersections of banded classes are banded. -/
theorem IsBandedClass.inter (h : IsBandedClass Z) (h' : IsBandedClass Z') :
    IsBandedClass (Local.Sub.inter Z Z') := by
  obtain ⟨Q, ι, Φ, hmono, hiff⟩ := h
  obtain ⟨Q', ι', Φ', hmono', hiff'⟩ := h'
  refine ⟨fun _ _ y ↦ Q y ∧ Q' y, ι ⊕ ι', Sum.elim Φ Φ', ?_, fun x ↦ ?_⟩
  · rintro (i | i) _ _ y t c c' hle h
    exacts [hmono i y t c c' hle h, hmono' i y t c c' hle h]
  · refine ⟨fun hx ↦ ⟨fun s ↦ ⟨((hiff x).1 hx.1).1 s, ((hiff' x).1 hx.2).1 s⟩, ?_⟩,
      fun hx ↦ ⟨(hiff x).2 ⟨fun s ↦ (hx.1 s).1, fun i ↦ hx.2 (.inl i)⟩,
        (hiff' x).2 ⟨fun s ↦ (hx.1 s).2, fun i ↦ hx.2 (.inr i)⟩⟩⟩
    rintro (i | i)
    exacts [((hiff x).1 hx.1).2 i, ((hiff' x).1 hx.2).2 i]

/-- Intersections of classes kept by restrictions are kept by them. -/
theorem IsRestrictionClosed.inter (h : IsRestrictionClosed Z) (h' : IsRestrictionClosed Z') :
    IsRestrictionClosed (Local.Sub.inter Z Z') :=
  fun _ _ _ _ hr hσ ↦ ⟨h _ _ _ _ hr hσ.1, h' _ _ _ _ hr hσ.2⟩

/-- A class given by a condition on members is banded. -/
theorem IsMemberwise.isBandedClass (h : IsMemberwise Z) : IsBandedClass Z := by
  obtain ⟨Q, -, hiff⟩ := h
  exact ⟨Q, Empty, fun i ↦ i.elim, fun i ↦ i.elim,
    fun x ↦ (hiff x).trans ⟨fun h ↦ ⟨h, fun i ↦ i.elim⟩, And.left⟩⟩

/-- A class given by a stable condition on members is kept by restrictions. -/
theorem IsMemberwise.isRestrictionClosed (h : IsMemberwise Z) : IsRestrictionClosed Z := by
  obtain ⟨Q, hst, hiff⟩ := h
  exact fun σ τ c φ hr hσ ↦ (hiff τ).2 fun s ↦
    hst (hr.atParam s) ((hiff σ).1 hσ (c s))

/-- A condition on each point and its value gives a class of this kind. -/
theorem IsMemberwise.of_forall {Z : Local.Sub (fieldBord D)}
    (R : Bordism.Ambient n → D.Value → Prop)
    (hiff : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord D).obj d).obj L),
      Z.Mem x ↔ ∀ p : (StructuredFamily.family
          (x : StructuredFamily (fieldStructure D) _ _ _)).total,
        R p.1.1 (value (x : StructuredFamily (fieldStructure D) _ _ _) p)) :
    IsMemberwise Z := by
  refine ⟨fun _ _ y ↦ ∀ p : y.family.total, R p.1.1 (value y p), ?_, fun {d L} x ↦ ?_⟩
  · intro m m' k k' y y' φ h hy p
    rw [h.value_eq p.1 p.2 (h.mem_total p.2)]
    exact hy ⟨_, h.mem_total p.2⟩
  · let x' : StructuredFamily (fieldStructure D) _ _ _ := x
    refine (hiff x).trans ⟨fun h s p ↦ h (DimensionOne.pullPoint _ x'.family p), fun h p ↦ ?_⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    have hp : ((p.1.1, stdSimplex.vertex 0) : Point n 0) ∈ (atParam x' p.1.2).family.total :=
      mem_iUnion.2 ⟨β, hβ⟩
    exact h p.1.2 ⟨_, hp⟩

/-- The bordisms all of whose values have a property are given by a condition on members. -/
theorem isMemberwise_valueSub (P : D.Value → Prop) : IsMemberwise (Opens.valueSub D P) :=
  .of_forall (fun _ v ↦ P v) fun _ ↦ Iff.rfl

section Comap

variable (v : C(D.Value, E.Value)) (hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x))
  {W : Local.Sub (fieldBord E)}
  (hZ : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord D).obj d).obj L),
    Z.Mem x ↔ W.Mem (((fieldBordMap v hv).app d).app L x))

include hZ

end Comap

end CobordismSingularities.Excision
