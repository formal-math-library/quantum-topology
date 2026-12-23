import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing

/-!
# Continuous families of submanifolds with a field

A member is a partial function on a vector space `E` with values in a kind of fields: its domain
is a submanifold and its value at a point is the field there.  A family over a space of parameters
is continuous in the `C^∞` topology: the graph of the domains is a fibrewise submanifold which is
closed in `U × P`, and the values are continuous on the graph and admissible for the tangent
spaces.  Families may escape through the ends of `U`.

## Main definitions

* `CobordismProgram.Submanifolds.FieldKind`: values which sit at tangent spaces and are moved by
  linear maps.
* `CobordismProgram.Submanifolds.IsFamily`: families of members over a space of parameters.
* `CobordismProgram.Submanifolds.restrict`: the part of a member in a set.

## Main results

* `CobordismProgram.Submanifolds.IsFamily.comp`: pullback along continuous maps.
* `CobordismProgram.Submanifolds.IsFamily.of_local`: families are local in point and parameter.
* `CobordismProgram.Submanifolds.IsFamily.of_closedCover`: families glue along finite closed
  covers of the parameters.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A kind of fields on submanifolds of `E`: a space of values, those admissible at a point with
given tangent space, and the action of linear maps on them. -/
structure FieldKind (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The values. -/
  Value : Type
  /-- The topology of the values. -/
  [topology : TopologicalSpace Value]
  /-- Which values may sit at a point with given tangent space. -/
  IsAdmissible : Submodule ℝ E → Value → Prop
  /-- The image of a value under a linear map. -/
  map : (E →L[ℝ] E) → Value → Value
  /-- The identity moves nothing. -/
  map_id : ∀ y, map (ContinuousLinearMap.id ℝ E) y = y
  /-- Composites act by composition. -/
  map_comp : ∀ L L' y, map (L.comp L') y = map L (map L' y)
  /-- Only the restriction to the tangent space matters. -/
  map_congr : ∀ {W y} {L L' : E →L[ℝ] E}, IsAdmissible W y → EqOn L L' W → map L y = map L' y
  /-- Maps injective on the tangent space keep values admissible. -/
  isAdmissible_map : ∀ {W y} {L : E →L[ℝ] E}, IsAdmissible W y → InjOn L W →
    IsAdmissible (W.map L.toLinearMap) (map L y)
  /-- Values move continuously. -/
  continuous_map : Continuous fun q : (E →L[ℝ] E) × Value ↦ map q.1 q.2

/-- The topology of values. -/
instance (D : FieldKind E) : TopologicalSpace D.Value :=
  D.topology

/-- A member: the value of the field at each point of a subset, none outside it. -/
abbrev Member (D : FieldKind E) : Type := E → Option D.Value

variable {D : FieldKind E} {P P' : Type*}

/-- The subset of a member. -/
def carrier (μ : Member D) : Set E := {e | (μ e).isSome}

/-- The empty member. -/
def emptyMember (D : FieldKind E) : Member D := fun _ ↦ none

/-- The empty member has no points. -/
theorem carrier_emptyMember : carrier (emptyMember D) = ∅ :=
  eq_empty_of_forall_notMem fun e he ↦ by simp [carrier, emptyMember] at he

/-- Off its points a member has no value. -/
theorem eq_none_of_notMem {μ : Member D} {e : E} (he : e ∉ carrier μ) : μ e = none :=
  Option.not_isSome_iff_eq_none.1 he

open Classical in
/-- The part of a member in a set. -/
def restrict (U : Set E) (μ : Member D) : Member D := fun e ↦ if e ∈ U then μ e else none

/-- Inside the set a restricted member is the member. -/
theorem restrict_of_mem {U : Set E} (μ : Member D) {e : E} (he : e ∈ U) :
    restrict U μ e = μ e := by
  simp [restrict, he]

/-- Outside the set a restricted member has no value. -/
theorem restrict_of_notMem {U : Set E} (μ : Member D) {e : E} (he : e ∉ U) :
    restrict U μ e = none := by
  simp [restrict, he]

/-- The points of a restricted member. -/
theorem carrier_restrict (U : Set E) (μ : Member D) :
    carrier (restrict U μ) = carrier μ ∩ U := by
  ext e
  by_cases he : e ∈ U <;> simp [carrier, restrict, he]

/-- Restrictions compose to the intersection. -/
theorem restrict_restrict (U V : Set E) (μ : Member D) :
    restrict U (restrict V μ) = restrict (U ∩ V) μ := by
  funext e
  by_cases h : e ∈ U <;> by_cases h' : e ∈ V <;> simp [restrict, h, h']

/-- The graph of the subsets of a family of members. -/
def familyGraph (v : P → Member D) : Set (E × P) := {p | p.1 ∈ carrier (v p.2)}

/-- The value of a family of members at a point of its graph. -/
def fieldValue (v : P → Member D) (p : familyGraph v) : D.Value := (v p.1.2 p.1.1).get p.2

/-- The value of a family at a point of its graph. -/
theorem some_fieldValue (v : P → Member D) (p : familyGraph v) :
    some (fieldValue v p) = v p.1.2 p.1.1 :=
  Option.some_get _

/-- Lying in the graph depends only on the value. -/
theorem mem_familyGraph_congr {v : P → Member D} {v' : P' → Member D} {p : E × P} {p' : E × P'}
    (h : v p.2 p.1 = v' p'.2 p'.1) : p ∈ familyGraph v ↔ p' ∈ familyGraph v' := by
  show (v p.2 p.1).isSome = true ↔ (v' p'.2 p'.1).isSome = true
  rw [h]

/-- Equal values give equal fields. -/
theorem fieldValue_congr {v : P → Member D} {v' : P' → Member D} {p : familyGraph v}
    {p' : familyGraph v'} (h : v p.1.2 p.1.1 = v' p'.1.2 p'.1.1) :
    fieldValue v p = fieldValue v' p' := by
  simp only [fieldValue, h]

/-- The span of the tangent cone of a set. -/
abbrev tangentSpan (S : Set E) (e : E) : Submodule ℝ E := Submodule.span ℝ (tangentConeAt ℝ S e)

/-- A member which agrees near a point with an admissible one is admissible there. -/
theorem isAdmissible_congr {μ μ' : Member D} {e : E} (h : μ =ᶠ[𝓝 e] μ') (he : e ∈ carrier μ)
    (he' : e ∈ carrier μ')
    (ha : D.IsAdmissible (tangentSpan (carrier μ') e) ((μ' e).get he')) :
    D.IsAdmissible (tangentSpan (carrier μ) e) ((μ e).get he) := by
  have hS : tangentSpan (carrier μ) e = tangentSpan (carrier μ') e := by
    refine congrArg (Submodule.span ℝ) (tangentConeAt_congr ?_)
    exact nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 (h.mono fun x hx ↦ by
      show (μ x).isSome = true ↔ (μ' x).isSome = true
      rw [hx]))
  simpa only [hS, h.eq_of_nhds] using ha

variable [FiniteDimensional ℝ E] [TopologicalSpace P] [TopologicalSpace P']

/-- A family over `P` of `d`-dimensional submanifolds closed in `U`, with a field of kind `D`,
continuous in the `C^∞` topology. -/
structure IsFamily (D : FieldKind E) (d : ℕ) (U : Set E) (v : P → Member D) : Prop where
  subset : ∀ s, carrier (v s) ⊆ U
  isSubmanifold : IsFibrewiseSubmanifold d (familyGraph v)
  isClosed : ∀ p ∈ closure (familyGraph v), p.1 ∈ U → p ∈ familyGraph v
  continuous_value : Continuous (fieldValue v)
  isAdmissible : ∀ p : familyGraph v,
    D.IsAdmissible (tangentSpan (carrier (v p.1.2)) p.1.1) (fieldValue v p)

namespace IsFamily

variable {d : ℕ} {U : Set E} {v : P → Member D}

/-- The empty family. -/
theorem empty : IsFamily D d U fun _ : P ↦ emptyMember D := by
  have h : familyGraph (fun _ : P ↦ emptyMember D) = ∅ :=
    eq_empty_of_forall_notMem fun p hp ↦ by
      simp [familyGraph, carrier_emptyMember] at hp
  have hi : IsEmpty (familyGraph fun _ : P ↦ emptyMember D) := isEmpty_coe_sort.2 h
  exact ⟨fun _ ↦ by simp [carrier_emptyMember], h ▸ IsFibrewiseSubmanifold.empty,
    fun p hp _ ↦ by simp [h] at hp, continuous_of_const fun a ↦ isEmptyElim a,
    fun p ↦ isEmptyElim p⟩

/-- Families pull back along continuous maps of parameters. -/
theorem comp (hv : IsFamily D d U v) (φ : C(P', P)) : IsFamily D d U (v ∘ φ) where
  subset s := hv.subset (φ s)
  isSubmanifold := hv.isSubmanifold.preimage φ.continuous
  isClosed p hp hU := hv.isClosed (p.1, φ p.2)
    (map_mem_closure (f := fun q : E × P' ↦ (q.1, φ q.2)) (continuous_fst.prodMk (φ.continuous.comp
      continuous_snd)) hp fun _ h ↦ h) hU
  continuous_value := by
    let f : familyGraph (v ∘ φ) → familyGraph v := fun p ↦ ⟨(p.1.1, φ p.1.2), p.2⟩
    have hf : Continuous f := ((continuous_fst.comp continuous_subtype_val).prodMk
      (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    exact hv.continuous_value.comp hf
  isAdmissible p := hv.isAdmissible ⟨(p.1.1, φ p.1.2), p.2⟩

/-- Families are local in the point and the parameter. -/
theorem of_local (hsub : ∀ s, carrier (v s) ⊆ U)
    (h : ∀ e ∈ U, ∀ s, ∃ (W : Set (E × P)) (w : P → Member D) (U' : Set E), IsOpen W ∧
      (e, s) ∈ W ∧ IsFamily D d U' w ∧ e ∈ U' ∧ ∀ q ∈ W, v q.2 q.1 = w q.2 q.1) :
    IsFamily D d U v where
  subset := hsub
  isSubmanifold := IsFibrewiseSubmanifold.of_local fun p hp ↦ by
    obtain ⟨W, w, U', hW, hpW, hw, -, heq⟩ := h p.1 (hsub _ hp) p.2
    refine ⟨familyGraph w, W, hw.isSubmanifold, ?_, hW, hpW, fun q hq ↦ ?_⟩
    · exact (mem_familyGraph_congr (heq p hpW)).1 hp
    · exact mem_familyGraph_congr (heq q hq)
  isClosed p hp hU := by
    obtain ⟨W, w, U', hW, hpW, hw, hU', heq⟩ := h p.1 hU p.2
    have h₁ : p ∈ closure (W ∩ familyGraph v) := hW.inter_closure ⟨hpW, hp⟩
    have hWw : W ∩ familyGraph v ⊆ familyGraph w := fun q hq ↦
      (mem_familyGraph_congr (heq q hq.1)).1 hq.2
    exact (mem_familyGraph_congr (heq p hpW)).2 (hw.isClosed p (closure_mono hWw h₁) hU')
  continuous_value := continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨W, w, U', hW, hpW, hw, -, heq⟩ := h p.1.1 (hsub _ p.2) p.1.2
    let W' : Set (familyGraph v) := Subtype.val ⁻¹' W
    have hW' : IsOpen W' := hW.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt ?_ (hW'.mem_nhds hpW)
    rw [continuousOn_iff_continuous_domRestrict]
    let f : W' → familyGraph w := fun q ↦ ⟨q.1.1, (mem_familyGraph_congr (heq q.1.1 q.2)).1 q.1.2⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (hw.continuous_value.comp hf).congr fun q ↦
      fieldValue_congr (heq q.1.1 q.2).symm
  isAdmissible p := by
    obtain ⟨W, w, U', hW, hpW, hw, -, heq⟩ := h p.1.1 (hsub _ p.2) p.1.2
    have hev : v p.1.2 =ᶠ[𝓝 p.1.1] w p.1.2 :=
      eventually_of_mem ((hW.preimage (Continuous.prodMk_left p.1.2)).mem_nhds hpW)
        fun e he ↦ heq (e, p.1.2) he
    have hp : p.1 ∈ familyGraph w := (mem_familyGraph_congr (heq p.1 hpW)).1 p.2
    exact isAdmissible_congr hev p.2 hp (hw.isAdmissible ⟨p.1, hp⟩)

/-- Families glue along finite closed covers of the parameters. -/
theorem of_closedCover {ι : Type*} [Finite ι] (C : ι → Set P) (hC : ∀ j, IsClosed (C j))
    (hcov : ∀ s, ∃ j, s ∈ C j) (hv : ∀ j, IsFamily D d U fun s : C j ↦ v s) :
    IsFamily D d U v where
  subset s := by
    obtain ⟨j, hj⟩ := hcov s
    exact (hv j).subset ⟨s, hj⟩
  isSubmanifold := IsFibrewiseSubmanifold.of_closedCover hC hcov fun j ↦ (hv j).isSubmanifold
  isClosed p hp hU := by
    have hu : familyGraph v = ⋃ j, familyGraph v ∩ Prod.snd ⁻¹' C j := by
      ext q
      simpa using fun _ ↦ hcov q.2
    rw [hu, closure_iUnion_of_finite, mem_iUnion] at hp
    obtain ⟨j, hj⟩ := hp
    have hpC : p.2 ∈ C j := closure_minimal inter_subset_right
      ((hC j).preimage continuous_snd) hj
    have hin : Topology.IsInducing fun q : E × C j ↦ (q.1, (q.2 : P)) :=
      Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
    have hmem : (p.1, (⟨p.2, hpC⟩ : C j)) ∈ closure (familyGraph fun s : C j ↦ v s) := by
      rw [hin.closure_eq_preimage_closure_image]
      refine closure_mono ?_ hj
      rintro q ⟨hq, hqC⟩
      exact ⟨(q.1, ⟨q.2, hqC⟩), hq, rfl⟩
    exact (hv j).isClosed (p.1, ⟨p.2, hpC⟩) hmem hU
  continuous_value := by
    refine (locallyFinite_of_finite fun j ↦ {q : familyGraph v | q.1.2 ∈ C j}).continuous
      (iUnion_eq_univ_iff.2 fun q ↦ hcov _)
      (fun j ↦ (hC j).preimage (continuous_snd.comp continuous_subtype_val)) fun j ↦
        continuousOn_iff_continuous_domRestrict.2 ?_
    let f : {q : familyGraph v | q.1.2 ∈ C j} → familyGraph fun s : C j ↦ v s :=
      fun q ↦ ⟨(q.1.1.1, ⟨q.1.1.2, q.2⟩), q.1.2⟩
    have hf : Continuous f :=
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          _)).subtype_mk _
    exact (hv j).continuous_value.comp hf
  isAdmissible p := by
    obtain ⟨j, hj⟩ := hcov p.1.2
    exact (hv j).isAdmissible ⟨(p.1.1, ⟨p.1.2, hj⟩), p.2⟩

end IsFamily

end CobordismProgram.Submanifolds
