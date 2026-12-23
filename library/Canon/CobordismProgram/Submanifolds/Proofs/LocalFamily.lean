import Canon.CobordismProgram.Submanifolds.Proofs.Family

/-!
# Families of submanifolds over an open set of points and parameters

Being a family is local: on an open set `W` of pairs of a point and a parameter it asks that the
graph is a fibrewise submanifold closed in `W`, with continuous admissible values there.  Families
are the functions to members which are such on the members of an open cover.

## Main definitions

* `CobordismProgram.Submanifolds.IsFamilyOn`: families over an open set.

## Main results

* `CobordismProgram.Submanifolds.IsFamily.isFamilyOn`: families restrict.
* `CobordismProgram.Submanifolds.IsFamilyOn.congr`: only the values on the set matter.
* `CobordismProgram.Submanifolds.IsFamily.of_isFamilyOn`: families are made from such.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {D : FieldKind E} {d : ℕ} {U : Set E} {v : P → Member D}
  {W W' : Set (E × P)}

/-- A family over the set `W` of points and parameters. -/
structure IsFamilyOn (D : FieldKind E) (d : ℕ) (W : Set (E × P)) (v : P → Member D) : Prop where
  isSubmanifold : IsFibrewiseSubmanifold d (familyGraph v ∩ W)
  isClosed : ∀ p ∈ closure (familyGraph v ∩ W), p ∈ W → p ∈ familyGraph v
  continuous_value :
    Continuous fun p : ↥(familyGraph v ∩ W) ↦ fieldValue v ⟨p.1, p.2.1⟩
  isAdmissible : ∀ p : familyGraph v, p.1 ∈ W →
    D.IsAdmissible (tangentSpan (carrier (v p.1.2)) p.1.1) (fieldValue v p)

/-- A family is one over every open set of points of `U` and parameters. -/
theorem IsFamily.isFamilyOn (hv : IsFamily D d U v) (hW : IsOpen W) (hWU : W ⊆ U ×ˢ univ) :
    IsFamilyOn D d W v where
  isSubmanifold := IsFibrewiseSubmanifold.of_local fun _ hp ↦
    ⟨familyGraph v, W, hv.isSubmanifold, hp.1, hW, hp.2, fun _ hq ↦ and_iff_left hq⟩
  isClosed p hp hpW := hv.isClosed p (closure_mono inter_subset_left hp) (hWU hpW).1
  continuous_value := hv.continuous_value.comp
    (continuous_subtype_val.subtype_mk fun p : ↥(familyGraph v ∩ W) ↦ p.2.1)
  isAdmissible p _ := hv.isAdmissible p

/-- Over an open set only the values there matter. -/
theorem IsFamilyOn.congr (hv : IsFamilyOn D d W v) (hW' : IsOpen W') (hWW : W' ⊆ W)
    {v' : P → Member D} (h : ∀ q ∈ W', v' q.2 q.1 = v q.2 q.1) : IsFamilyOn D d W' v' := by
  have hset : ∀ q ∈ W', (q ∈ familyGraph v' ↔ q ∈ familyGraph v ∩ W) := fun q hq ↦
    (mem_familyGraph_congr (h q hq)).trans ⟨fun h' ↦ ⟨h', hWW hq⟩, fun h' ↦ h'.1⟩
  have hsub : familyGraph v' ∩ W' ⊆ familyGraph v ∩ W := fun q hq ↦ (hset q hq.2).1 hq.1
  refine ⟨IsFibrewiseSubmanifold.of_local fun p hp ↦ ⟨familyGraph v ∩ W, W', hv.isSubmanifold,
      hsub hp, hW', hp.2, fun q hq ↦ ⟨fun h' ↦ hsub h', fun h' ↦ ⟨(hset q hq).2 h', hq⟩⟩⟩,
    fun p hp hpW ↦ (hset p hpW).2 ⟨hv.isClosed p (closure_mono hsub hp) (hWW hpW), hWW hpW⟩,
    ?_, fun p hpW ↦ ?_⟩
  · exact (hv.continuous_value.comp
      (continuous_subtype_val.subtype_mk fun p : ↥(familyGraph v' ∩ W') ↦ hsub p.2)).congr
        fun p ↦ (fieldValue_congr (h p.1 p.2.2)).symm
  · have hev : v' p.1.2 =ᶠ[𝓝 p.1.1] v p.1.2 :=
      eventually_of_mem ((hW'.preimage (Continuous.prodMk_left p.1.2)).mem_nhds hpW)
        fun e he ↦ h (e, p.1.2) he
    exact isAdmissible_congr hev p.2 (hsub ⟨p.2, hpW⟩).1
      (hv.isAdmissible ⟨p.1, (hsub ⟨p.2, hpW⟩).1⟩ (hWW hpW))

/-- Members inside `U` which near every point of `U` and parameter form a family over an open set
form a family. -/
theorem IsFamily.of_isFamilyOn (hsub : ∀ s, carrier (v s) ⊆ U)
    (h : ∀ e ∈ U, ∀ s, ∃ W, IsOpen W ∧ (e, s) ∈ W ∧ IsFamilyOn D d W v) :
    IsFamily D d U v where
  subset := hsub
  isSubmanifold := IsFibrewiseSubmanifold.of_local fun p hp ↦ by
    obtain ⟨W, hW, hpW, hv⟩ := h p.1 (hsub _ hp) p.2
    exact ⟨familyGraph v ∩ W, W, hv.isSubmanifold, ⟨hp, hpW⟩, hW, hpW,
      fun q hq ↦ (and_iff_left hq).symm⟩
  isClosed p hp hU := by
    obtain ⟨W, hW, hpW, hv⟩ := h p.1 hU p.2
    refine hv.isClosed p ?_ hpW
    rw [inter_comm]
    exact hW.inter_closure ⟨hpW, hp⟩
  continuous_value := continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨W, hW, hpW, hv⟩ := h p.1.1 (hsub _ p.2) p.1.2
    refine ContinuousOn.continuousAt ?_ ((hW.preimage continuous_subtype_val).mem_nhds hpW)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hv.continuous_value.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun q : {q : familyGraph v // q.1 ∈ W} ↦ ⟨q.1.2, q.2⟩)
  isAdmissible p := by
    obtain ⟨W, -, hpW, hv⟩ := h p.1.1 (hsub _ p.2) p.1.2
    exact hv.isAdmissible p hpW

end CobordismProgram.Submanifolds
