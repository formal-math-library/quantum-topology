import Canon.CobordismSingularities.Proofs.Excision.ConfigSplit
import Canon.CobordismSingularities.Proofs.Excision.LinkedGamma
import Canon.CobordismSingularities.Proofs.Excision.MemberClass

/-!
# Classes of families with a linkage

What the Gamma step asks of a class is that its members have linked labels and that splitting
along a linked colouring stays in it.  The configurations have both for their linkage, and both
pass to preimages along maps of values, to larger linkages and to classes cut down by conditions
on members which survive linked splittings.

## Main definitions

* `CobordismSingularities.Excision.linkagePreimage v R`: a linkage pulled back along a map of
  values.
* `CobordismSingularities.Excision.HasLinkedLabels R Z`, `IsSplitClosed R Z`: the two properties.
* `CobordismSingularities.Excision.IsSplitInvariant R Q`: the condition on members.

## Main results

* `CobordismSingularities.Excision.hasLinkedLabels_configSub`, `isSplitClosed_configSub`.
* `HasLinkedLabels.valuePreimage`, `IsSplitClosed.valuePreimage`, `IsSplitClosed.memberInter`.
* `CobordismSingularities.Excision.isLocal_singleSub_le_linkedNarrowSub_of_split`: the Gamma step.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value fieldBordMap)
open CobordismLow.Generic (atParam)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Tower (PartProperty IsPartProperty labelAt splitField coloursObj singleSub)

variable {n : ℕ} {D E : FieldType n}

/-- A linkage pulled back along a map of values. -/
def linkagePreimage (v : D.Value → E.Value) (R : Linkage E) : Linkage D :=
  {w | ((w.1.1, v w.1.2), (w.2.1, v w.2.2)) ∈ R}

/-- The preimage of a closed linkage along a continuous map is closed. -/
theorem isClosed_linkagePreimage (v : C(D.Value, E.Value)) {R : Linkage E} (hR : IsClosed R) :
    IsClosed (linkagePreimage v R) :=
  hR.preimage (((continuous_fst.comp continuous_fst).prodMk
    (v.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (v.continuous.comp (continuous_snd.comp continuous_snd))))

variable (R : Linkage D) (Z : Local.Sub (fieldBord D))

/-- The labels of the members of a class give linked points one label. -/
def HasLinkedLabels : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n} (σ : ((fieldBord D).obj d).obj L), Z.Mem σ →
    IsLinkedConst R (σ : StructuredFamily (fieldStructure D) _ _ _)
      (labelAt (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)))

/-- Splitting a member of a class along a linked colouring stays in the class. -/
def IsSplitClosed : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n} (σ : ((fieldBord D).obj d).obj L), Z.Mem σ →
    ∀ {N : ℕ} (c : (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)).total → Fin N) (hc : IsLocallyConstant c),
      IsLinkedConst R (σ : StructuredFamily (fieldStructure D) _ _ _) c →
        Z.Mem (d := (coloursObj N, d.2))
          (splitField (σ : StructuredFamily (fieldStructure D) _ _ _) c hc)

variable {R Z}

/-- A larger linkage has fewer linked colourings. -/
theorem IsLinkedConst.mono {R' : Linkage D} (h : R ⊆ R') {m : ℕ} {k : Fin n → ℕ}
    {a : SimplexCategory} {σ : StructuredFamily (fieldStructure D) m k a} {ι : Type*}
    {c : σ.family.total → ι} (hc : IsLinkedConst R' σ c) : IsLinkedConst R σ c :=
  fun p q hpq htq hR ↦ hc p q hpq htq (h hR)

/-- A class closed under splittings is so for larger linkages. -/
theorem IsSplitClosed.mono (hZ : IsSplitClosed R Z) {R' : Linkage D} (h : R ⊆ R') :
    IsSplitClosed R' Z :=
  fun σ hσ _ c hc hlink ↦ hZ σ hσ c hc (hlink.mono h)

/-- Labels linked for two linkages are linked for their union. -/
theorem HasLinkedLabels.union (hZ : HasLinkedLabels R Z) {R' : Linkage D}
    (hZ' : HasLinkedLabels R' Z) : HasLinkedLabels (R ∪ R') Z :=
  fun σ hσ p q hpq htq hR ↦ hR.elim (hZ σ hσ p q hpq htq) (hZ' σ hσ p q hpq htq)

/-- A smaller class has linked labels as well. -/
theorem HasLinkedLabels.anti (hZ : HasLinkedLabels R Z) {Z' : Local.Sub (fieldBord D)}
    (h : Z' ≤ Z) : HasLinkedLabels R Z' :=
  fun σ hσ ↦ hZ σ (h σ hσ)

section Preimage

variable {v : C(D.Value, E.Value)} {hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x)}
  {R : Linkage E} {Z : Local.Sub (fieldBord E)}

/-- Linked labels pass to preimages along maps of values. -/
theorem HasLinkedLabels.valuePreimage (hZ : HasLinkedLabels R Z) :
    HasLinkedLabels (linkagePreimage v R) (Z.preimage (fieldBordMap v hv)) :=
  fun {L d} σ hσ p q hpq htq hR ↦ hZ (((fieldBordMap v hv).app d).app L σ) hσ p q hpq htq hR

/-- Closedness under linked splittings passes to preimages along maps of values. -/
theorem IsSplitClosed.valuePreimage (hZ : IsSplitClosed R Z) :
    IsSplitClosed (linkagePreimage v R) (Z.preimage (fieldBordMap v hv)) := by
  intro L d σ hσ N c hc hlink
  let σ' : StructuredFamily (fieldStructure E) _ _ _ := ((fieldBordMap v hv).app d).app L σ
  have h := hZ (((fieldBordMap v hv).app d).app L σ) hσ c hc hlink
  refine (congrArg Z.Mem ?_).mp h
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

end Preimage

section Members

variable (R)
  (Q : ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄, StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)

/-- A condition on members survives linked splittings. -/
def IsSplitInvariant : Prop :=
  ∀ {m : ℕ} {k : Fin n → ℕ} {y : StructuredFamily (fieldStructure D) m k ⦋0⦌} {N : ℕ}
    (c : y.family.total → Fin N) (hc : IsLocallyConstant c), IsLinkedConst R y c → Q y →
      Q (splitField y c hc)

variable {R Q}

/-- The member of a split family is the split member. -/
theorem atParam_splitField {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) {N : ℕ} (c : σ.family.total → Fin N)
    (hc : IsLocallyConstant c) (s : Canon.TopologicalSimplex a.len) :
    ∃ (c' : (atParam σ s).family.total → Fin N) (hc' : IsLocallyConstant c'),
      (∀ p, ∃ h : (p.1.1, s) ∈ σ.family.total, c' p = c ⟨_, h⟩) ∧
        atParam (splitField σ c hc) s = splitField (atParam σ s) c' hc' := by
  let u : C(Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len, Canon.TopologicalSimplex a.len) :=
    ContinuousMap.const _ s
  have hp : ∀ p : (atParam σ s).family.total, ((p.1.1, s) : Point n a.len) ∈ σ.family.total :=
    fun p ↦ (Stage.isPiece_pullField (b := ⦋0⦌) 0 σ u).mem_total p.1 p.2
  let c' : (atParam σ s).family.total → Fin N := fun p ↦ c ⟨_, hp p⟩
  have hc' : IsLocallyConstant c' := hc.comp_continuous
    ((continuous_subtype_val.fst.prodMk continuous_const).subtype_mk _)
  refine ⟨c', hc', fun p ↦ ⟨hp p, rfl⟩, StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl
    (funext fun t ↦ Set.ext fun p ↦ ?_)) fun p h h' ↦ ?_⟩
  · constructor
    · rintro h
      obtain ⟨h₁, h₂⟩ := (Tower.mem_part_splitField σ c hc).1 h
      obtain ⟨β, hβ⟩ := mem_iUnion.1 h₁
      exact (Tower.mem_part_splitField _ c' hc').2 ⟨mem_iUnion.2 ⟨β, hβ⟩, h₂⟩
    · rintro h
      obtain ⟨h₁, h₂⟩ := (Tower.mem_part_splitField _ c' hc').1 h
      exact (Tower.mem_part_splitField σ c hc).2 ⟨hp ⟨p, h₁⟩, h₂⟩
  · have h₁ := ((Tower.isPiece_splitField σ c hc).trans
      (Stage.isPiece_pullField (b := ⦋0⦌) 0 (splitField σ c hc) u)).value_eq p h
    have h₂ := ((Stage.isPiece_pullField (b := ⦋0⦌) 0 σ u).trans
      (Tower.isPiece_splitField (atParam σ s) c' hc')).value_eq p h'
    exact h₁.trans h₂.symm

/-- Being closed under linked splittings passes to the members with an invariant condition. -/
theorem IsSplitClosed.memberInter (hZ : IsSplitClosed R Z) {hQ : IsMemberInvariant Q}
    (hQs : IsSplitInvariant R Q) : IsSplitClosed R (Local.Sub.inter (memberSub hQ) Z) := by
  refine fun {L d} σ hσ N c hc hlink ↦ ⟨mem_memberSub.2 fun s ↦ ?_, hZ σ hσ.2 c hc hlink⟩
  let σ' : StructuredFamily (fieldStructure D) _ _ _ := σ
  obtain ⟨c', hc', hcc, e⟩ := atParam_splitField σ' c hc s
  refine (congrArg (fun y ↦ Q y) e).mpr (hQs c' hc' ?_ (mem_memberSub.1 hσ.1 s))
  intro p q hpq htq hR
  obtain ⟨hp, ep⟩ := hcc p
  obtain ⟨hq, eq⟩ := hcc q
  rw [ep, eq]
  refine hlink ⟨_, hp⟩ ⟨_, hq⟩ rfl htq ?_
  have e := pointValue_piece (Stage.isPiece_pullField (b := ⦋0⦌) 0 σ'
    (ContinuousMap.const _ s))
  exact (e p ▸ e q ▸ hR :)

end Members

section Config

variable {k : ℕ} (X : SingularityShape n k)

/-- The labels of configurations respect the cone linkage. -/
theorem hasLinkedLabels_configSub : HasLinkedLabels (coneLinkage X) (configSub X) :=
  fun _ hσ ↦ IsConfig.isLinkedConst_part hσ

/-- Configurations split along linked colourings are configurations. -/
theorem isSplitClosed_configSub (hk : k ≤ n) : IsSplitClosed (coneLinkage X) (configSub X) :=
  fun _ hσ _ _ hc hlink ↦ IsConfig.splitField hk hσ hc hlink

end Config

/-- **The Gamma step in a class with a linkage.** The members inside one allowed open set include
locally in the linked narrow ones. -/
theorem isLocal_singleSub_le_linkedNarrowSub_of_split {G : PartProperty D} (hG : IsPartProperty G)
    (hZ : IsExcisionClass Z) (hlabel : HasLinkedLabels R Z) (hsplit : IsSplitClosed R Z)
    (hle : Local.Sub.inter (singleSub hG) Z ≤ Local.Sub.inter (linkedNarrowSub R hG) Z) :
    Local.IsLocal (Local.Sub.homOfLE hle) :=
  isLocal_singleSub_le_linkedNarrowSub hG hlabel
    (fun x hx hlink ↦ hsplit x.fam hx x.colour x.isColouring.1 hlink)
    hZ.pull hZ.local_parameter hle

end CobordismSingularities.Excision
