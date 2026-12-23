import Canon.CobordismProgram.Submanifolds.Proofs.Space

/-!
# Changing the values of families

A partial map of values acts on members by keeping the points whose value is in its domain.  It
carries families to families when, along the family, its domain is open and closed, it is
continuous there and it keeps values admissible.

## Main definitions

* `CobordismProgram.Submanifolds.bindValue c μ`: the member with its values changed by `c`.

## Main results

* `CobordismProgram.Submanifolds.IsFamily.bindValue`
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D D' D'' : FieldKind E}

/-- The member whose value at a point is the image of the value under a partial map, and which
omits the points whose value is outside the domain of the map. -/
def bindValue (c : D.Value → Option D'.Value) (μ : Member D) : Member D' :=
  fun e ↦ (μ e).bind c

/-- The points of a changed member. -/
theorem mem_carrier_bindValue {c : D.Value → Option D'.Value} {μ : Member D} {e : E} :
    e ∈ carrier (bindValue c μ) ↔ ∃ y, μ e = some y ∧ (c y).isSome := by
  show ((μ e).bind c).isSome = true ↔ _
  cases μ e <;> simp

/-- A changed member is contained in the member. -/
theorem carrier_bindValue_subset (c : D.Value → Option D'.Value) (μ : Member D) :
    carrier (bindValue c μ) ⊆ carrier μ := fun _ he ↦ by
  obtain ⟨y, hy, -⟩ := mem_carrier_bindValue.1 he
  exact Option.isSome_iff_exists.2 ⟨y, hy⟩

/-- The empty member stays empty. -/
theorem bindValue_emptyMember (c : D.Value → Option D'.Value) :
    bindValue c (emptyMember D) = emptyMember D' :=
  rfl

/-- Changes compose. -/
theorem bindValue_bindValue (c : D.Value → Option D'.Value) (c' : D'.Value → Option D''.Value)
    (μ : Member D) : bindValue c' (bindValue c μ) = bindValue (fun y ↦ (c y).bind c') μ :=
  funext fun e ↦ by simp [bindValue, Option.bind_assoc]

/-- The trivial change changes nothing. -/
theorem bindValue_some (μ : Member D) : bindValue some μ = μ :=
  funext fun e ↦ Option.bind_fun_some (μ e)

variable [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P] {d : ℕ} {U : Set E}
  {v : P → Member D}

/-- Changing the values of a family gives a family, for a partial map whose domain is open and
closed along the family and which is continuous there and keeps values admissible. -/
theorem IsFamily.bindValue (hv : IsFamily D d U v) {c : D.Value → Option D'.Value}
    (hO : IsClopen {p : familyGraph v | (c (fieldValue v p)).isSome})
    (hc : Continuous fun p : {p : familyGraph v | (c (fieldValue v p)).isSome} ↦
      (c (fieldValue v p.1)).get p.2)
    (hadm : ∀ W y y', D.IsAdmissible W y → c y = some y' → D'.IsAdmissible W y') :
    IsFamily D' d U fun s ↦ Submanifolds.bindValue c (v s) := by
  set O := {p : familyGraph v | (c (fieldValue v p)).isSome}
  have hmem : ∀ q : E × P, q ∈ familyGraph (fun s ↦ Submanifolds.bindValue c (v s)) ↔
      ∃ h : q ∈ familyGraph v, (⟨q, h⟩ : familyGraph v) ∈ O := fun q ↦ by
    refine mem_carrier_bindValue.trans ⟨fun ⟨y, hy, hcy⟩ ↦ ?_, fun ⟨h, hq⟩ ↦ ?_⟩
    · have h : q ∈ familyGraph v := Option.isSome_iff_exists.2 ⟨y, hy⟩
      have e : fieldValue v ⟨q, h⟩ = y :=
        Option.some_injective _ ((some_fieldValue v ⟨q, h⟩).trans hy)
      exact ⟨h, show (c (fieldValue v ⟨q, h⟩)).isSome by rwa [e]⟩
    · exact ⟨_, (some_fieldValue v ⟨q, h⟩).symm, hq⟩
  obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 hO.isOpen
  obtain ⟨C, hCc, hC⟩ := isClosed_induced_iff.1 hO.isClosed
  have hiff : ∀ q : E × P, q ∈ W → (q ∈ familyGraph (fun s ↦ Submanifolds.bindValue c (v s)) ↔
      q ∈ familyGraph v) := fun q hqW ↦ by
    refine (hmem q).trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rw [← hW]
    exact hqW
  refine ⟨fun s ↦ (carrier_bindValue_subset c _).trans (hv.subset s), ?_, fun q hq hqU ↦ ?_, ?_,
    fun p ↦ ?_⟩
  · refine IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_
    obtain ⟨h, hqO⟩ := (hmem q).1 hq
    rw [← hW] at hqO
    exact ⟨familyGraph v, W, hv.isSubmanifold, h, hWo, hqO, fun q' hq' ↦ hiff q' hq'⟩
  · have hsub : familyGraph (fun s ↦ Submanifolds.bindValue c (v s)) ⊆ familyGraph v ∩ C :=
      fun q' hq' ↦ by
        obtain ⟨h, hq'O⟩ := (hmem q').1 hq'
        rw [← hC] at hq'O
        exact ⟨h, hq'O⟩
    have h : q ∈ familyGraph v :=
      hv.isClosed q (closure_mono (hsub.trans inter_subset_left) hq) hqU
    refine (hmem q).2 ⟨h, ?_⟩
    rw [← hC]
    exact closure_minimal (hsub.trans inter_subset_right) hCc hq
  · let f : familyGraph (fun s ↦ Submanifolds.bindValue c (v s)) → O :=
      fun p ↦ ⟨⟨p.1, ((hmem p.1).1 p.2).1⟩, ((hmem p.1).1 p.2).2⟩
    have hf : Continuous f := (continuous_subtype_val.subtype_mk _).subtype_mk _
    refine (hc.comp hf).congr fun p ↦ Option.some_injective _ ?_
    show some ((c (fieldValue v (f p).1)).get (f p).2) = some (fieldValue _ p)
    rw [Option.some_get, some_fieldValue]
    show c (fieldValue v (f p).1) = (v p.1.2 p.1.1).bind c
    rw [← some_fieldValue v (f p).1]
    rfl
  · obtain ⟨h, hpO⟩ := (hmem p.1).1 p.2
    have hy : c (fieldValue v ⟨p.1, h⟩) =
        some (fieldValue (fun s ↦ Submanifolds.bindValue c (v s)) p) := by
      rw [some_fieldValue]
      show _ = (v p.1.2 p.1.1).bind c
      rw [← some_fieldValue v ⟨p.1, h⟩]
      rfl
    have ha := hadm _ _ _ (hv.isAdmissible ⟨p.1, h⟩) hy
    have hpW : p.1 ∈ W := by
      rw [← hW] at hpO
      exact hpO
    have hS : tangentSpan (carrier (Submanifolds.bindValue c (v p.1.2))) p.1.1 =
        tangentSpan (carrier (v p.1.2)) p.1.1 := by
      refine congrArg (Submodule.span ℝ) (tangentConeAt_congr
        (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_)))
      exact eventually_of_mem ((hWo.preimage (Continuous.prodMk_left p.1.2)).mem_nhds hpW)
        fun e he ↦ hiff (e, p.1.2) he
    show D'.IsAdmissible (tangentSpan (carrier (Submanifolds.bindValue c (v p.1.2))) p.1.1) _
    rw [hS]
    exact ha

end CobordismProgram.Submanifolds
