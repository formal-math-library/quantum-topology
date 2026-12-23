import Canon.CobordismLow.Structured.Proofs.Frames.OverEmpty
import Canon.CobordismSingularities.Proofs.Excision.LinkedGamma
import Canon.CobordismSingularities.Proofs.Excision.ValueParts

/-!
# Splitting a class of families along a clopen set of values

Let a class of families of bordisms with fields carry a linkage, as the configurations of strata
do, and let a clopen set of values contain with a point all points linked with it.  Then the class
is, for every target, the disjoint union of its members with all values in the set and of those
with all values outside.  So the configurations over a base that is a disjoint union split into
the configurations over the pieces.

## Main definitions

* `CobordismSingularities.Collar.clopenPart C S b`: the members with all values on one side.

## Main results

* `CobordismSingularities.Collar.isLocal_sigmaDesc_union`: two parts with locally empty
  intersection.
* `CobordismSingularities.Collar.isLocal_empty_valueSub_false`: the families without points.
* `CobordismSingularities.Collar.isLocal_sigmaDesc_clopenPart`: the splitting.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow CobordismSingularities.Excision
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismLow.Tower (IsPartProperty Splitting labelAt singleSub)

section TwoParts

variable {N : ℕ} {F : Local.Diagram N} (A : Bool → Local.Sub F)

/-- A part lies in the union of two. -/
theorem le_union_pair (b : Bool) : A b ≤ Local.Sub.union (A true) (A false) :=
  fun _ _ _ h ↦ by
    cases b
    · exact Or.inr h
    · exact Or.inl h

/-- The map of a disjoint union of parts into the diagram. -/
abbrev sumMap : Local.sigmaDiagram (fun b ↦ (A b).toDiagram) ⟶ F :=
  Local.sigmaDesc fun b ↦ (A b).ι

/-- A summand goes into its part. -/
theorem mapsInto_sumMap (b : Bool) : Local.Sub.MapsInto (sumMap A)
    (Local.Sub.range (Local.sigmaι (X := fun b ↦ (A b).toDiagram) b)) (A b) := by
  rintro d l _ ⟨y, rfl⟩
  exact y.2

/-- A summand is isomorphic to its part. -/
theorem isIso_restrictMap_sumMap (b : Bool) :
    IsIso (Local.Sub.restrictMap (sumMap A) _ (A b) (mapsInto_sumMap A b)) := by
  refine ⟨Local.Sub.lift (Local.sigmaι (X := fun b ↦ (A b).toDiagram) b) _
    (fun y ↦ ⟨y, rfl⟩), ?_, ?_⟩
  · refine Local.Sub.hom_ext fun z hz ↦ ?_
    obtain ⟨y, rfl⟩ := hz
    rfl
  · exact (cancel_mono (A b).ι).1 rfl

/-- Distinct summands have no common simplex. -/
theorem isEmpty_inter_range {d : Local.Index N} {l : SimplexCategoryᵒᵖ} :
    IsEmpty (((Local.Sub.inter (Local.Sub.range (Local.sigmaι (X := fun b ↦ (A b).toDiagram) true))
      (Local.Sub.range
        (Local.sigmaι (X := fun b ↦ (A b).toDiagram) false))).toDiagram.obj d).obj l) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨z, ⟨y, hy⟩, ⟨y', hy'⟩⟩ := z
  exact Bool.noConfusion (congrArg Sigma.fst (hy.trans hy'.symm) :)

/-- Every simplex of a disjoint union lies in a summand. -/
theorem mem_union_range {d : Local.Index N} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.sigmaDiagram fun b ↦ (A b).toDiagram).obj d).obj l) :
    (Local.Sub.union (Local.Sub.range (Local.sigmaι (X := fun b ↦ (A b).toDiagram) true))
      (Local.Sub.range (Local.sigmaι (X := fun b ↦ (A b).toDiagram) false))).Mem z := by
  obtain ⟨b, z⟩ := z
  cases b
  · exact Or.inr ⟨z, rfl⟩
  · exact Or.inl ⟨z, rfl⟩

/-- **Two parts.** The disjoint union of two parts with locally empty intersection maps locally to
their union. -/
theorem isLocal_sigmaDesc_union
    (h : Local.IsLocal (Local.Sub.empty (Local.Sub.inter (A true) (A false)).toDiagram).ι) :
    Local.IsLocal (Local.sigmaDesc fun b ↦ Local.Sub.homOfLE (le_union_pair A b)) := by
  have hsum : ∀ b, Local.IsLocal (Local.Sub.restrictMap (sumMap A) _ (A b)
      (mapsInto_sumMap A b)) := fun b ↦
    have := isIso_restrictMap_sumMap A b
    Local.isLocal_of_isIso _
  let f := Local.Sub.restrictMap (sumMap A)
      (Local.Sub.inter (Local.Sub.range (Local.sigmaι (X := fun b ↦ (A b).toDiagram) true))
        (Local.Sub.range (Local.sigmaι (X := fun b ↦ (A b).toDiagram) false)))
      (Local.Sub.inter (A true) (A false))
      fun z hz ↦ ⟨mapsInto_sumMap A _ z hz.1, mapsInto_sumMap A _ z hz.2⟩
  have hinter : Local.IsLocal f := by
    let e := Local.Sub.lift f (Local.Sub.empty (Local.Sub.inter (A true) (A false)).toDiagram)
      fun z ↦ (isEmpty_inter_range A).elim z
    have : IsIso e := Local.Sub.isIso_of_isEmpty e (fun _ _ ↦ isEmpty_inter_range A)
      fun _ _ ↦ ⟨fun z ↦ z.2⟩
    rw [← Local.Sub.lift_ι f (Local.Sub.empty (Local.Sub.inter (A true) (A false)).toDiagram)
      fun z ↦ (isEmpty_inter_range A).elim z]
    exact (Local.isLocal_of_isIso e).comp h
  let j := Local.Sub.lift (𝟙 (Local.sigmaDiagram fun b ↦ (A b).toDiagram)) _ (mem_union_range A)
  have : IsIso j := Local.Sub.isIso_lift _ _ _ (fun {_ _} _ _ e ↦ e) fun z _ ↦ ⟨z, rfl⟩
  have e : Local.sigmaDesc (fun b ↦ Local.Sub.homOfLE (le_union_pair A b)) =
      j ≫ Local.Sub.restrictMap (sumMap A) _ (Local.Sub.union (A true) (A false))
        fun z hz ↦ hz.imp (mapsInto_sumMap A _ z) (mapsInto_sumMap A _ z) :=
    (cancel_mono (Local.Sub.union (A true) (A false)).ι).1 rfl
  rw [e]
  exact (Local.isLocal_of_isIso j).comp (Local.Sub.isLocal_restrictMap_union (sumMap A)
    (mapsInto_sumMap A true) (mapsInto_sumMap A false) (hsum true) (hsum false) hinter)

end TwoParts

variable {n : ℕ} {D : FieldType n}

variable (D) in
/-- The families without points are locally empty. -/
theorem isLocal_empty_valueSub_false :
    Local.IsLocal (Local.Sub.empty (valueSub D fun _ ↦ False).toDiagram).ι := by
  let D₀ : FieldType n := Opens.colouredType D (J := Empty) (fun _ _ ↦ True) fun _ _ _ h ↦ h
  let v : C(D₀.Value, D.Value) := ⟨Prod.fst, continuous_fst⟩
  have hv : ∀ W x, D₀.IsAdmissible W x → D.IsAdmissible W (v x) := fun _ _ h ↦ h.1
  have : IsEmpty D₀.Value := ⟨fun x ↦ x.2.elim⟩
  let full := valueSub D₀ fun _ ↦ False
  have hfull : IsIso full.ι :=
    ⟨Local.Sub.lift (𝟙 _) full fun {_ _} _ p ↦ isEmptyElim (value _ p), rfl, rfl⟩
  let Z := Local.Sub.restrictMap (Opens.fieldBordMap v hv) full (valueSub D fun _ ↦ False)
    (Opens.mapsInto_fieldBordMap v hv fun _ ↦ False)
  have hZ : IsIso Z := Opens.isIso_restrictMap_fieldBordMap v hv (fun _ ↦ False)
    ⟨⟨Subsingleton.elim _ _⟩, Function.injective_of_subsingleton _⟩
    (fun _ x ↦ isEmptyElim x) fun _ h ↦ h.elim
  let α : (Local.Sub.empty (valueSub D fun _ ↦ False).toDiagram).toDiagram ⟶ fieldBord D₀ :=
    (Local.Sub.empty _).ι ≫ inv Z ≫ full.ι
  have e : (Local.Sub.empty (valueSub D fun _ ↦ False).toDiagram).ι =
      α ≫ inv full.ι ≫ Z := by simp [α]
  rw [e]
  exact (isLocal_fieldBord_of_isEmpty α fun _ _ ↦ ⟨fun z ↦ z.2⟩).comp (Local.isLocal_of_isIso _)

variable (C : Local.Sub (fieldBord D)) (S : Set D.Value)

/-- The members of a class with all values in a set, or all outside it. -/
def clopenPart (b : Bool) : Local.Sub (fieldBord D) :=
  Local.Sub.inter (valueSub D fun v ↦ (v ∈ S ↔ b = true)) C

/-- A part of the class lies in it. -/
theorem clopenPart_le (b : Bool) : clopenPart C S b ≤ C :=
  Local.Sub.inter_le_right _ _

/-- The points with values on one side. -/
def sideSet (b : Bool) : Set (Canon.Bordism.Ambient n × D.Value) :=
  {w | (w.2 ∈ S) ↔ b = true}

variable {C S} (hempty : valueSub D (fun _ ↦ False) ≤ C)

include hempty in
/-- The two parts meet in the families without points. -/
theorem inter_clopenPart :
    Local.Sub.inter (clopenPart C S true) (clopenPart C S false) = valueSub D fun _ ↦ False :=
  Local.Sub.ext fun _ ↦ ⟨fun h p ↦ Bool.false_ne_true ((h.2.1 p).1 ((h.1.1 p).2 rfl)),
    fun h ↦ ⟨⟨fun p ↦ (h p).elim, hempty _ h⟩, fun p ↦ (h p).elim, hempty _ h⟩⟩

variable {R : Linkage D} (hS : IsClopen S)
  (hlabel : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n} (σ : ((fieldBord D).obj d).obj L),
    C.Mem σ → IsLinkedConst R (σ : StructuredFamily (fieldStructure D) _ _ _)
      (labelAt (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _))))
  (hside : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n} (σ : ((fieldBord D).obj d).obj L),
    C.Mem σ → ∀ p q, p.1.2 = q.1.2 → p.1.1.2 = q.1.1.2 →
      (pointValue (σ : StructuredFamily (fieldStructure D) _ _ _) p,
        pointValue (σ : StructuredFamily (fieldStructure D) _ _ _) q) ∈ R →
      (value (σ : StructuredFamily (fieldStructure D) _ _ _) p ∈ S ↔
        value (σ : StructuredFamily (fieldStructure D) _ _ _) q ∈ S))
  (hsplit : ∀ {G : Tower.PartProperty D} (hG : IsPartProperty G) {L : SimplexCategoryᵒᵖ}
    {d : Local.Index n} (x : Splitting G L d), C.Mem x.fam →
      IsLinkedConst R (x.fam : StructuredFamily (fieldStructure D) _ _ _) x.colour →
        C.Mem (x.arrow hG).fam)
  (hpull : ∀ {d : Local.Index n} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    {x : ((fieldBord D).obj d).obj (op (SimplexCategory.mk l))},
      C.Mem x → C.Mem ((Stage.fieldPullbacks D).pull u x))
  (hloc : Tower.IsLocalInParameter C)

include hS in
/-- The sets of points with values on the two sides are open. -/
theorem isOpen_sideSet (b : Bool) :
    IsOpen (sideSet (D := D) S b) := by
  cases b
  · simpa [sideSet, Set.preimage] using hS.1.isOpen_compl.preimage
      (continuous_snd (X := Canon.Bordism.Ambient n) (Y := D.Value))
  · simpa [sideSet, Set.preimage] using hS.2.preimage
      (continuous_snd (X := Canon.Bordism.Ambient n) (Y := D.Value))

include hS in
/-- A family has a colouring by allowed parts according to the sides of its values; it respects
the linkage when linked points are on one side. -/
theorem exists_isLinkedColouring_side {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a)
    (h : ∀ p q : σ.family.total, p.1.2 = q.1.2 → p.1.1.2 = q.1.1.2 →
      (pointValue σ p, pointValue σ q) ∈ R → (value σ p ∈ S ↔ value σ q ∈ S)) :
    ∃ (N : ℕ) (c : σ.family.total → Fin N), IsLinkedColouring
      (valueParts fun b : Bool ↦ sideSet S b)
      R σ c := by
  classical
  have hv : Continuous fun p : σ.family.total ↦ value σ p :=
    (σ.str : TangentField D σ.family.total).continuous_value
  obtain ⟨U₁, hU₁, e₁⟩ := isOpen_induced_iff.1 (hS.2.preimage hv)
  obtain ⟨U₀, hU₀, e₀⟩ := isOpen_induced_iff.1 (hS.1.isOpen_compl.preimage hv)
  refine ⟨2, fun p ↦ if value σ p ∈ S then 1 else 0, ⟨?_, ![U₀, U₁],
    Fin.forall_fin_two.2 ⟨hU₀, hU₁⟩, fun p ↦ ?_⟩, fun p q hs ht hR ↦ ?_⟩
  · have hc : Continuous fun x : D.Value ↦ if x ∈ S then (1 : Fin 2) else 0 :=
      continuous_if (fun x hx ↦ by simp [hS.frontier_eq] at hx) continuousOn_const
        continuousOn_const
    exact (IsLocallyConstant.iff_continuous _).2 (hc.comp hv)
  · by_cases hp : value σ p ∈ S <;> simp only [hp, if_true, if_false]
    · exact ⟨(Set.ext_iff.1 e₁ p).2 hp, Or.inr ⟨true, fun q hq ↦
        iff_of_true ((Set.ext_iff.1 e₁ q).1 hq) rfl⟩⟩
    · exact ⟨(Set.ext_iff.1 e₀ p).2 hp, Or.inr ⟨false, fun q hq ↦
        iff_of_false ((Set.ext_iff.1 e₀ q).1 hq) Bool.false_ne_true⟩⟩
  · exact if_congr (h p q hs ht hR) rfl rfl

include hside in
/-- Every member of the class is linked narrow for the two sides. -/
theorem le_linkedNarrowSub_side :
    C ≤ linkedNarrowSub R (isPartProperty_valueParts (isOpen_sideSet hS)) :=
  fun _ _ σ hσ ↦ linkedPartSub_le_linkedNarrowSub R _ σ
    (exists_isLinkedColouring_side hS _ (hside σ hσ))

/-- The members inside one side are those with all values on one side. -/
theorem inter_singleSub_eq :
    Local.Sub.inter (singleSub (isPartProperty_valueParts (isOpen_sideSet hS))) C =
      Local.Sub.union (clopenPart C S true) (clopenPart C S false) := by
  refine Local.Sub.ext fun σ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (mem_singleSub_valueParts (isOpen_sideSet hS) σ).1 h.1 with he | ⟨b, hb⟩
    · exact Or.inl ⟨fun p ↦ he.elim p, h.2⟩
    · cases b
      · exact Or.inr ⟨hb, h.2⟩
      · exact Or.inl ⟨hb, h.2⟩
  · exact h.elim
      (fun h ↦ ⟨(mem_singleSub_valueParts (isOpen_sideSet hS) σ).2 (Or.inr ⟨true, h.1⟩), h.2⟩)
      fun h ↦ ⟨(mem_singleSub_valueParts (isOpen_sideSet hS) σ).2 (Or.inr ⟨false, h.1⟩), h.2⟩

/-- Inclusions of equal subdiagrams are local together. -/
theorem isLocal_homOfLE_congr {N : ℕ} {F : Local.Diagram N} {T T' W W' : Local.Sub F} {h : T ≤ T'}
    (h' : W ≤ W') (e : T = W) (e' : T' = W') (hl : Local.IsLocal (Local.Sub.homOfLE h)) :
    Local.IsLocal (Local.Sub.homOfLE h') := by
  subst e e'
  exact hl

variable (C S) in
/-- The members with all values on one side lie in the class. -/
theorem union_clopenPart_le :
    Local.Sub.union (clopenPart C S true) (clopenPart C S false) ≤ C :=
  fun _ _ _ h ↦ h.elim (fun h ↦ h.2) fun h ↦ h.2

include hS hlabel hside hsplit hpull hloc in
/-- The members with all values on one side include locally in the class. -/
theorem isLocal_union_clopenPart :
    Local.IsLocal (Local.Sub.homOfLE (union_clopenPart_le C S)) := by
  have hle : Local.Sub.inter (singleSub (isPartProperty_valueParts (isOpen_sideSet hS))) C ≤
      Local.Sub.inter (linkedNarrowSub R (isPartProperty_valueParts (isOpen_sideSet hS))) C :=
    fun _ _ σ h ↦ ⟨le_linkedNarrowSub_side hS hside σ h.2, h.2⟩
  exact isLocal_homOfLE_congr _ (inter_singleSub_eq hS)
    (le_antisymm (Local.Sub.inter_le_right _ _)
      fun _ _ σ h ↦ ⟨le_linkedNarrowSub_side hS hside σ h, h⟩)
    (isLocal_singleSub_le_linkedNarrowSub _ hlabel (hsplit _) hpull hloc hle)

include hempty hS hlabel hside hsplit hpull hloc in
/-- **Splitting.** The class is locally the disjoint union of its parts on the two sides. -/
theorem isLocal_sigmaDesc_clopenPart :
    Local.IsLocal (Local.sigmaDesc fun b ↦ Local.Sub.homOfLE (clopenPart_le C S b)) := by
  have hpair : Local.IsLocal (Local.Sub.empty (Local.Sub.inter (clopenPart C S true)
      (clopenPart C S false)).toDiagram).ι := by
    rw [inter_clopenPart hempty]
    exact isLocal_empty_valueSub_false D
  have e : Local.sigmaDesc (fun b ↦ Local.Sub.homOfLE (clopenPart_le C S b)) =
      Local.sigmaDesc (fun b ↦ Local.Sub.homOfLE (le_union_pair (clopenPart C S) b)) ≫
        Local.Sub.homOfLE (union_clopenPart_le C S) :=
    (cancel_mono C.ι).1 rfl
  rw [e]
  exact (isLocal_sigmaDesc_union (clopenPart C S) hpair).comp
    (isLocal_union_clopenPart hS hlabel hside hsplit hpull hloc)

end CobordismSingularities.Collar
