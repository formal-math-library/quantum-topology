import Canon.CobordismProgram.Collapse.Proofs.PlaneMember
import Canon.CobordismProgram.Theta.Proofs.StableParts

/-!
# Loops of Thom spaces and loops of submanifolds over a subset of the base

The loops of the Thom space of the normal planes whose values have their points in a subset `T` of
the base are weakly equivalent, by the collapse, to the loops of closed submanifolds with values
over `T`.

## Main definitions

* `CobordismProgram.Collapse.thomPart`, `closedPart`: the classes of loops over `T`.
* `CobordismProgram.Collapse.collapsePart`: the collapse of loops.

## Main results

* `CobordismProgram.Collapse.isWeakEquivalence_collapsePart`
-/

open CategoryTheory Set CobordismProgram.Submanifolds CobordismProgram.Stages
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  (T : Set X) {N : ℕ}

variable {T}

/-- A foot over the subset gives a point over it. -/
theorem isOver_cut {o : Option (PlaneValue (kind θ N) d × EuclideanSpace ℝ (Fin N))}
    (h : ∀ a ∈ o, valuePoint a.1 ∈ T) : IsOver T (cut (euclideanPlaneMap θ N) o) :=
  fun a ha ↦ h a (mem_of_mem_thomKey_cut ha)

/-- A foot over the subset gives a member with values over it. -/
theorem valuesIn_toMember {o : Option (PlaneValue (kind θ N) d × EuclideanSpace ℝ (Fin N))}
    (h : ∀ a ∈ o, valuePoint a.1 ∈ T) : ValuesIn T (toMember (euclideanPlaneMap θ N) o) :=
  fun e y hy ↦ by
    rcases o with _ | a
    · cases hy
    · simp only [toMember, planeMember] at hy
      split_ifs at hy
      obtain rfl := Option.some.inj hy
      exact h a rfl

/-- Stretched data keep the values. -/
theorem valuePoint_mem_of_mem_expandData {t : ℝ}
    {o : Option (PlaneValue (kind θ N) d × EuclideanSpace ℝ (Fin N))}
    (h : ∀ a ∈ o, valuePoint a.1 ∈ T) : ∀ a ∈ expandData t o, valuePoint a.1 ∈ T := fun a ha ↦ by
  rcases o with _ | b
  · cases ha
  · simp only [expandData] at ha
    split_ifs at ha
    · obtain rfl := Option.some.inj ha
      exact h b rfl
    · cases ha

/-- The foot of a member over the subset is over it. -/
theorem valuePoint_mem_of_mem_footData {μ : Member (kind θ N)} (hμ : ValuesIn T μ) :
    ∀ a ∈ footData (euclideanPlaneMap θ N) μ, valuePoint a.1 ∈ T := fun a ha ↦ by
  unfold footData at ha
  split_ifs at ha with h
  · obtain rfl := Option.some.inj ha
    obtain ⟨ho, hm⟩ := h.choose_spec
    exact hμ h.choose.2 _ ((congrFun hm _).trans
      (planeMember_of_mem _ (self_mem_planeMember _ _ ho)))
  · cases ha

/-- The values of an interpolated member are over the subset. -/
theorem valuesIn_collapseAt (lam : I) {x : ThomPlanes (euclideanPlaneMap θ N)} (h : IsOver T x) :
    ValuesIn T (collapseAt θ lam x) :=
  valuesIn_toMember fun a ha ↦ by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact h b hb

variable (θ T) (q : ℕ)

/-- The loops of the Thom space of the normal planes over the subset. -/
abbrev thomPart (N : ℕ) : FamilyClass ((Fin q → I) → ThomPlanes (euclideanPlaneMap θ N)) :=
  (partPlanesClass θ T N).loops q (thomBase _)

/-- The loops of closed submanifolds with values over the subset. -/
abbrev closedPart (N : ℕ) : FamilyClass ((Fin q → I) → Member (kind θ N)) :=
  ((familyClass (kind θ N) d univ).sub (ValuesIn T)).loops q (emptyMember _)

/-- The loops of planes with values over the subset. -/
abbrev planePart (N : ℕ) : FamilyClass ((Fin q → I) → Member (kind θ N)) :=
  ((planeClass (kind θ N) d).sub (ValuesIn T)).loops q (emptyMember _)

/-- The collapse of loops over the subset. -/
def collapsePart (N : ℕ) : (thomPart θ T q N).space ⟶ (closedPart θ T q N).space :=
  FamilyClass.loopsHom q (collapseAt θ 1) (collapseAt_base θ 1) fun _ hv ↦
    ⟨(isMember_collapseAt hv.1 continuous_const).1, fun x ↦ valuesIn_collapseAt 1 (hv.2 x)⟩

/-- The kind of values over the subset. -/
def overKind (N : ℕ) : FieldKind (EuclideanSpace ℝ (Fin N)) :=
  { kind θ N with
    IsAdmissible := fun W y ↦ (kind θ N).IsAdmissible W y ∧ y.1 ∈ T
    map_congr := fun h ↦ (kind θ N).map_congr h.1
    isAdmissible_map := fun h hL ↦ ⟨(kind θ N).isAdmissible_map h.1 hL, h.2⟩ }

variable {θ T q} {P : Type} [TopologicalSpace P]

/-- Families of values over the subset are the families with values there. -/
theorem isFamily_overKind_iff {v : P → Member (kind θ N)} :
    IsFamily (overKind θ T N) d univ v ↔
      IsFamily (kind θ N) d univ v ∧ ∀ s, ValuesIn T (v s) := by
  refine ⟨fun h ↦ ⟨⟨h.subset, h.isSubmanifold, h.isClosed, h.continuous_value,
    fun p ↦ (h.isAdmissible p).1⟩, fun s e y hy ↦ ?_⟩, fun h ↦ ⟨h.1.subset, h.1.isSubmanifold,
    h.1.isClosed, h.1.continuous_value, fun p ↦ ⟨h.1.isAdmissible p, h.2 p.1.2 p.1.1 _
      (some_fieldValue v p).symm⟩⟩⟩
  have hp : (e, s) ∈ familyGraph v := Option.isSome_iff_exists.2 ⟨y, hy⟩
  obtain rfl : fieldValue v ⟨(e, s), hp⟩ = y :=
    Option.some_injective _ ((some_fieldValue v ⟨(e, s), hp⟩).trans hy)
  exact (h.isAdmissible ⟨(e, s), hp⟩).2

variable (θ T)

/-- The planes over the subset in the submanifolds over it. -/
def inclPlanePart (q N : ℕ) : (planePart θ T q N).space ⟶ (closedPart θ T q N).space :=
  FamilyClass.inclHom fun _ hv ↦ ⟨⟨hv.1.1.1, hv.1.2⟩, hv.2⟩

/-- The planes over the subset include into the submanifolds over it by a weak equivalence of
loops. -/
theorem isWeakEquivalence_inclPlanePart (q N : ℕ) :
    HigherCat.IsWeakEquivalence (inclPlanePart θ T q N) := by
  let D := overKind θ T N
  let a : ((planeClass D d).loops q (emptyMember D)).space ⟶ (planePart θ T q N).space :=
    FamilyClass.pushHom _ _ id fun v hv ↦
      ⟨⟨⟨(isFamily_overKind_iff.1 hv.1.1).1, hv.1.2⟩, (isFamily_overKind_iff.1 hv.1.1).2⟩, hv.2⟩
  have : IsIso a := FamilyClass.isIso_pushHom id id _
    (fun v hv ↦ ⟨⟨isFamily_overKind_iff.2 ⟨hv.1.1.1, hv.1.2⟩, hv.1.1.2⟩, hv.2⟩)
    (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  let b : (closedPart θ T q N).space ⟶ ((familyClass D d univ).loops q (emptyMember D)).space :=
    FamilyClass.pushHom _ _ id fun v hv ↦ ⟨isFamily_overKind_iff.2 hv.1, hv.2⟩
  have : IsIso b := FamilyClass.isIso_pushHom id id _
    (fun v hv ↦ ⟨isFamily_overKind_iff.1 hv.1, hv.2⟩) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  have h := (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_inclPlanesLoops D d q)
  have e : (a ≫ inclPlanePart θ T q N) ≫ b = FamilyClass.inclHom
      (F := (planeClass D d).loops q (emptyMember D))
      (G := (familyClass D d univ).loops q (emptyMember D)) fun _ hv ↦ ⟨hv.1.1, hv.2⟩ :=
    rfl
  rw [← e] at h
  exact .of_comp_left (HigherCat.isWeakEquivalence_of_isIso a)
    (.of_comp_right (HigherCat.isWeakEquivalence_of_isIso b) h)

/-- Blowing up of loops over the subset. -/
def blowUpPart (q N : ℕ) : (thomPart θ T q N).space ⟶ (planePart θ T q N).space :=
  FamilyClass.loopsHom q (blowUp _) (blowUp_base _) fun _ hv ↦
    ⟨isMember_blowUp (isPlaneMap_planeMap θ _) hv.1,
      fun x ↦ valuesIn_toMember (valuePoint_mem_of_mem_expandData (hv.2 x))⟩

/-- Blowing up is a weak equivalence of loops over the subset. -/
theorem isWeakEquivalence_blowUpPart (q N : ℕ) :
    HigherCat.IsWeakEquivalence (blowUpPart θ T q N) := by
  let L := euclideanPlaneMap θ N
  have hL : IsPlaneMap (kind θ N) L := isPlaneMap_planeMap θ _
  have hb : ∀ {P : Type} [TopologicalSpace P] {w : P → Member (kind θ N)},
      ((planeClass (kind θ N) d).sub (ValuesIn T)).IsMember w →
        ((continuousClass _).sub (IsOver T)).IsMember (squeeze L ∘ w) := fun hw ↦
    ⟨continuous_squeeze hL hw.1, fun x ↦ isOver_cut (valuePoint_mem_of_mem_footData (hw.2 x))⟩
  let g : (planePart θ T q N).space ⟶ (thomPart θ T q N).space :=
    FamilyClass.loopsHom q (squeeze L) (squeeze_empty L) fun _ hv ↦ hb hv
  refine HigherCat.isWeakEquivalence_of_homotopyInverse (blowUpPart θ T q N) g ?_ ?_
  · refine (FamilyClass.mk_pushHom_eq_of_homotopy
      (F := thomPart θ T q N) (G := thomPart θ T q N)
      (f := fun γ ↦ squeeze L ∘ blowUp L ∘ γ) (g := id) ?_ (fun _ hv ↦ hv)
      (fun γ t u ↦ thomHomotopy L (γ u) (σ t)) ?_ ?_ ?_)
    · exact fun v hv ↦ ⟨hb ⟨isMember_blowUp hL hv.1.1,
        fun x ↦ valuesIn_toMember (valuePoint_mem_of_mem_expandData (hv.1.2 x))⟩, fun x u hu ↦ by
        show squeeze L (blowUp L (v x u)) = thomBase L
        rw [hv.2 x u hu, blowUp_base, squeeze_empty]⟩
    · refine fun {P} _ v hv ↦ ⟨⟨?_, fun p ↦ ?_⟩, fun x u hu ↦ ?_⟩
      · exact (continuous_thomHomotopy (L := L)).comp
          (f := fun p : (P × I) × (Fin q → I) ↦ ((v p.1.1 p.2, σ p.1.2) : ThomPlanes L × I))
          ((hv.1.1.comp (f := fun p : (P × I) × (Fin q → I) ↦
            ((p.1.1, p.2) : P × (Fin q → I))) (by fun_prop)).prodMk
              (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)))
      · exact isOver_cut (valuePoint_mem_of_mem_expandData (hv.1.2 (p.1.1, p.2)))
      · show thomHomotopy L (v x.1 u) (σ x.2) = thomBase L
        rw [hv.2 x.1 u hu]
        rfl
    · intro P _ v hv x
      funext u
      show thomHomotopy L (v x u) (σ 0) = _
      rw [unitInterval.symm_zero, thomHomotopy_one]
      rfl
    · intro P _ v hv x
      funext u
      show thomHomotopy L (v x u) (σ 1) = _
      rw [unitInterval.symm_one, thomHomotopy_zero]
      rfl
  · refine (FamilyClass.mk_pushHom_eq_of_homotopy
      (F := planePart θ T q N) (G := planePart θ T q N)
      (f := fun γ ↦ blowUp L ∘ squeeze L ∘ γ) (g := id) ?_ (fun _ hv ↦ hv)
      (fun γ t u ↦ memberHomotopy L (γ u) (σ t)) ?_ ?_ ?_)
    · exact fun v hv ↦ ⟨⟨isMember_blowUp hL (continuous_squeeze hL hv.1.1),
        fun x ↦ valuesIn_toMember (valuePoint_mem_of_mem_expandData ((hb hv.1).2 x))⟩,
        fun x u hu ↦ by
          show blowUp L (squeeze L (v x u)) = emptyMember _
          rw [hv.2 x u hu, squeeze_empty, blowUp_base]⟩
    · refine fun {P} _ v hv ↦ ⟨⟨?_, fun p ↦ ?_⟩, fun x u hu ↦ ?_⟩
      · exact (planeClass (kind θ N) d).comp (isMember_memberHomotopy hL hv.1.1)
          ⟨fun p : (P × I) × (Fin q → I) ↦ ((p.1.1, p.2), σ p.1.2), by fun_prop⟩
      · exact valuesIn_toMember (valuePoint_mem_of_mem_expandData
          (valuePoint_mem_of_mem_footData (hv.1.2 (p.1.1, p.2))))
      · show memberHomotopy L (v x.1 u) (σ x.2) = emptyMember _
        rw [hv.2 x.1 u hu, memberHomotopy,
          show emptyMember (kind θ N) = toMember L none from rfl, footData_toMember L (by simp)]
        rfl
    · intro P _ v hv x
      funext u
      show memberHomotopy L (v x u) (σ 0) = _
      obtain ⟨O, a, -, -, horth, hin, hout, -, -⟩ := exists_footData hL hv.1.1
      rw [unitInterval.symm_zero, memberHomotopy_one]
      · rfl
      intro b hb'
      by_cases h : (x, u) ∈ O
      · obtain rfl := Option.some_injective _ ((hin ⟨_, h⟩).symm.trans hb')
        exact horth _
      · have h0 := (hout (x, u) h).symm.trans hb'
        simp at h0
    · intro P _ v hv x
      funext u
      show memberHomotopy L (v x u) (σ 1) = _
      obtain ⟨O, a, -, -, -, -, -, -, heq⟩ := exists_footData hL hv.1.1
      rw [unitInterval.symm_one, memberHomotopy]
      have h0 : ∀ o : Option (PlaneValue (kind θ N) d × EuclideanSpace ℝ (Fin N)),
          expandData ((0 : I) : ℝ) o = o := fun o ↦ by
        rcases o with _ | b <;> simp [expandData, stretch]
      rw [h0]
      exact heq (x, u)

/-- **The collapse** is a weak equivalence of loops over every subset. -/
theorem isWeakEquivalence_collapsePart (q N : ℕ) :
    HigherCat.IsWeakEquivalence (collapsePart θ T q N) := by
  refine ((isWeakEquivalence_blowUpPart θ T q N).comp
    (isWeakEquivalence_inclPlanePart θ T q N)).of_homotopyClass_eq ?_
  refine FamilyClass.mk_pushHom_eq_of_homotopy (F := thomPart θ T q N) (G := closedPart θ T q N)
    (f := fun γ ↦ blowUp _ ∘ γ) (g := fun γ ↦ collapseAt θ 1 ∘ γ) ?_ ?_
    (fun γ t u ↦ collapseAt θ t (γ u)) ?_ ?_ ?_
  · exact fun v hv ↦ ⟨⟨(isMember_blowUp (isPlaneMap_planeMap θ _) hv.1.1).1,
      fun x ↦ valuesIn_toMember (valuePoint_mem_of_mem_expandData (hv.1.2 x))⟩,
      fun x u hu ↦ (congrArg _ (hv.2 x u hu)).trans (blowUp_base _)⟩
  · exact fun v hv ↦ ⟨⟨(isMember_collapseAt hv.1.1 continuous_const).1,
      fun x ↦ valuesIn_collapseAt 1 (hv.1.2 x)⟩,
      fun x u hu ↦ (congrArg _ (hv.2 x u hu)).trans (collapseAt_base θ 1)⟩
  · refine fun {P} _ v hv ↦ ⟨⟨(isMember_collapseAt
      (f := fun p : (P × I) × (Fin q → I) ↦ v p.1.1 p.2)
      (τ := fun p ↦ p.1.2) (hv.1.1.comp (f := fun p : (P × I) × (Fin q → I) ↦
        ((p.1.1, p.2) : P × (Fin q → I))) (by fun_prop)) (by fun_prop)).1,
      fun p ↦ valuesIn_collapseAt _ (hv.1.2 (p.1.1, p.2))⟩, fun x u hu ↦ ?_⟩
    exact (congrArg _ (hv.2 x.1 u hu)).trans (collapseAt_base θ x.2)
  · exact fun v _ x ↦ funext fun u ↦ collapseAt_zero θ (v x u)
  · exact fun v _ x ↦ rfl

end CobordismProgram.Collapse
