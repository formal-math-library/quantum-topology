import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass
import Canon.CobordismProgram.Submanifolds.Proofs.Space
import Canon.CobordismProgram.ThomZoom.Proofs.Deformation

/-!
# The space of submanifolds of a vector space and its part of affine planes

The space of `d`-dimensional submanifolds closed in a Euclidean space `E`, with a field, contains
the part of the affine planes with a constant field together with the empty submanifold.  The
inclusion is a weak equivalence, by zooming.

## Main definitions

* `CobordismProgram.Submanifolds.IsPlaneMember`: an affine plane with a constant field, or nothing.
* `CobordismProgram.Submanifolds.planeClass`: the families of such members.

## Main results

* `CobordismProgram.Submanifolds.isWeakEquivalence_inclPlanesLoops`
-/

open Set Filter Canon.Bordism
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A member is a `d`-dimensional affine plane with a constant field, or empty. -/
def IsPlaneMember (D : FieldKind E) (d : ℕ) (μ : Member D) : Prop :=
  μ = emptyMember D ∨ ∃ (T : Submodule ℝ E) (a : E) (y : D.Value),
    Module.finrank ℝ T = d ∧ (∀ e, e ∈ carrier μ ↔ e - a ∈ T) ∧ ∀ e ∈ carrier μ, μ e = some y

/-- The families of affine planes with constant fields and of empty members. -/
def planeClass (D : FieldKind E) (d : ℕ) : FamilyClass (Member D) :=
  (familyClass D d univ).sub (IsPlaneMember D d)

/-- A family of closed submanifolds over a normal space of parameters deforms to a family of
planes, and members which are planes or empty stay so; an empty member stays empty. -/
theorem exists_familyPlaneDeformation {D : FieldKind E} {d : ℕ} {P : Type} [TopologicalSpace P]
    [NormalSpace P] {v : P → Member D} (hv : IsFamily D d univ v) :
    ∃ W : P × I → Member D, IsFamily D d univ W ∧ (∀ s, W (s, 0) = v s) ∧
      (∀ s, IsPlaneMember D d (W (s, 1))) ∧
      (∀ z, IsPlaneMember D d (v z.1) → IsPlaneMember D d (W z)) ∧
      ∀ z, v z.1 = emptyMember D → W z = emptyMember D := by
  classical
  obtain ⟨Z, μ, hZ, hZcl, hμ, hback, hstart, hend, hkeep⟩ :=
    exists_planeDeformation hv.isSubmanifold
      (isClosed_of_closure_subset fun p hp ↦ hv.isClosed p hp trivial)
  let W : P × I → Member D := fun z e ↦
    if (e, z) ∈ Z then v (μ (e, z)).2 (μ (e, z)).1 else none
  have hgraph : familyGraph W = Z := by
    ext ⟨e, z⟩
    show (W z e).isSome = true ↔ _
    by_cases he : (e, z) ∈ Z
    · simp only [W, he, if_true, iff_true]
      exact (hback _ he).1
    · simp [W, he]
  have hW : ∀ {q}, q ∈ Z → W q.2 q.1 = v (μ q).2 (μ q).1 := fun hq ↦ if_pos hq
  have hfam : IsFamily D d univ W := by
    refine ⟨fun _ ↦ subset_univ _, hgraph.symm ▸ hZ,
      fun p hp _ ↦ (hgraph.symm ▸ hZcl).closure_subset hp, ?_, fun p ↦ ?_⟩
    · let f : familyGraph W → familyGraph v := fun p ↦ ⟨μ p.1, (hback _ (hgraph.le p.2)).1⟩
      have hf : Continuous f := (hμ.comp continuous_subtype_val).subtype_mk _
      exact (hv.continuous_value.comp hf).congr fun p ↦
        (fieldValue_congr (hW (hgraph.le p.2))).symm
    · obtain ⟨hq, hsnd, htan⟩ := hback _ (hgraph.le p.2)
      have hval : fieldValue W p = fieldValue v ⟨μ p.1, hq⟩ :=
        fieldValue_congr (hW (hgraph.le p.2))
      have ha := hv.isAdmissible ⟨μ p.1, hq⟩
      rw [hval]
      convert ha using 1
      show tangentSpan {e | (e, p.1.2) ∈ familyGraph W} p.1.1 =
        tangentSpan {e | (e, (μ p.1).2) ∈ familyGraph v} (μ p.1).1
      have hset : {e | (e, p.1.2) ∈ familyGraph W} = {e | (e, p.1.2) ∈ Z} :=
        ext fun e ↦ hgraph ▸ Iff.rfl
      rw [hset, hsnd]
      exact htan
  have hplane : ∀ z, IsPlaneMember D d (v z.1) → IsPlaneMember D d (W z) := by
    rintro ⟨s, t⟩ hs
    have hemp : ∀ {z}, {x | (x, z) ∈ Z} = ∅ → W z = emptyMember D := fun hz ↦ funext fun e ↦
      if_neg (eq_empty_iff_forall_notMem.1 hz e)
    rcases hs with hs | ⟨T, a, y, hT, hcar, hy⟩
    · refine .inl (hemp (eq_empty_of_forall_notMem fun x hx ↦ ?_))
      obtain ⟨hq, hsnd, -⟩ := hback _ hx
      have hq' : (μ (x, (s, t))).1 ∈ carrier (v (μ (x, (s, t))).2) := hq
      rw [hsnd, show v s = emptyMember D from hs, carrier_emptyMember] at hq'
      exact hq'.elim
    · rcases hkeep s T (.inr ⟨a, fun x ↦ hcar x⟩) t with h | ⟨a', ha'⟩
      · exact .inl (hemp h)
      refine .inr ⟨T, a', y, hT, fun e ↦ ?_, fun e he ↦ ?_⟩
      · exact (iff_of_eq (congrArg (fun S : Set _ ↦ (e, (s, t)) ∈ S) hgraph)).trans (ha' e)
      · have he' : (e, (s, t)) ∈ Z := hgraph.le he
        obtain ⟨hq, hsnd, -⟩ := hback _ he'
        have hq' : (μ (e, (s, t))).1 ∈ carrier (v (μ (e, (s, t))).2) := hq
        rw [hW he']
        rw [hsnd] at hq' ⊢
        exact hy _ hq'
  refine ⟨W, hfam, fun s ↦ funext fun e ↦ ?_,
    fun s ↦ ?_, hplane, fun z hz ↦ funext fun e ↦ if_neg fun he ↦ ?_⟩
  · obtain ⟨hiff, hid⟩ := hstart e s
    by_cases he : (e, (s, (0 : I))) ∈ Z
    · rw [hW he, hid]
    · exact (if_neg he).trans (eq_none_of_notMem fun h ↦ he (hiff.2 h)).symm
  · obtain ⟨hfinal, hconst⟩ := hend s
    have hemp : {x | (x, (s, (1 : I))) ∈ Z} = ∅ → IsPlaneMember D d (W (s, 1)) := fun h ↦
      .inl (funext fun e ↦ if_neg (eq_empty_iff_forall_notMem.1 h e))
    rcases hfinal with h | ⟨T, hT, h | ⟨a, ha⟩⟩
    · exact hemp h
    · exact hemp h
    · have hmem : (a, (s, (1 : I))) ∈ Z := (ha a).2 (by simp)
      refine .inr ⟨T, a, fieldValue v ⟨μ (a, (s, 1)), (hback _ hmem).1⟩, hT, fun e ↦ ?_,
        fun e he ↦ ?_⟩
      · exact (iff_of_eq (congrArg (fun S : Set _ ↦ (e, (s, (1 : I))) ∈ S) hgraph)).trans (ha e)
      · rw [some_fieldValue]
        show W (s, 1) e = _
        have he' : (e, (s, (1 : I))) ∈ Z := hgraph.le he
        exact (hW he').trans (by rw [hconst e a he' hmem])

  · obtain ⟨hq, hsnd, -⟩ := hback _ he
    have hq' : (μ (e, z)).1 ∈ carrier (v (μ (e, z)).2) := hq
    rw [hsnd, hz, carrier_emptyMember] at hq'
    exact hq'

/-- **Zooming**: the loops of the affine planes with constant values and the empty member are
weakly equivalent to the loops of closed submanifolds, based at the empty member. -/
theorem isWeakEquivalence_inclPlanesLoops (D : FieldKind E) (d q : ℕ) :
    Canon.IsWeakEquivalence
      (FamilyClass.inclHom (F := (planeClass D d).loops q (emptyMember D))
        (G := (familyClass D d univ).loops q (emptyMember D)) fun _ hv ↦ ⟨hv.1.1, hv.2⟩) := by
  refine FamilyClass.isWeakEquivalence_inclHom_of_deformation _ fun l v hv hvb ↦ ?_
  obtain ⟨W, hW, hW₀, hW₁, hWp, hWe⟩ := exists_familyPlaneDeformation
    (P := Canon.TopologicalSimplex l × (Fin q → I)) (v := fun p ↦ v p.1 p.2) hv.1
  refine ⟨fun z t ↦ W ((z.1, t), z.2), ⟨?_, fun z t ht ↦ hWe _ (hv.2 z.1 t ht)⟩,
    fun s ↦ funext fun t ↦ hW₀ (s, t), ⟨⟨?_, fun p ↦ hW₁ _⟩, fun s t ht ↦ hWe _ (hv.2 s t ht)⟩,
    ⟨⟨?_, fun p ↦ hWp _ (hvb.1.2 (p.1.1, p.2))⟩, fun z t ht ↦ hWe _ (hv.2 z.1.1 t ht)⟩⟩
  · exact hW.comp (P' := (Canon.TopologicalSimplex l × I) × (Fin q → I))
      ⟨fun p ↦ ((p.1.1, p.2), p.1.2), by fun_prop⟩
  · exact hW.comp (P' := Canon.TopologicalSimplex l × (Fin q → I))
      ⟨fun p ↦ (p, 1), by fun_prop⟩
  · exact hW.comp (P' := ({s : Canon.TopologicalSimplex l // ∃ j, s.1 j = 0} × I) × (Fin q → I))
      ⟨fun p ↦ ((p.1.1.1, p.2), p.1.2), by fun_prop⟩

end CobordismProgram.Submanifolds
