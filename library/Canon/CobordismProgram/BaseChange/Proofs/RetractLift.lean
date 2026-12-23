import Canon.Lemmas.CobordismProgram.BaseChange.OpenLift
import Canon.Models.WeakEquivalence.Pairs

/-!
# Lifts over fibrewise retracts

A subset of a vector space times a simplex that is a retract, over the points of the simplex, of an
open neighbourhood has the lifts of a cube: the simplex is a cube, and lifts over open subsets of
cubes exist.

## Main results

* `CobordismProgram.BaseChange.HasCubeLifts.exists_lift_retract`
-/

open Set
open scoped Topology unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.BaseChange

/-- The simplex with its boundary is the cube with its boundary. -/
theorem exists_simplex_homeomorph_cube (l : ℕ) :
    ∃ h : stdSimplex ℝ (Fin (l + 1)) ≃ₜ (Fin l → I),
      ∀ x, x ∈ WeakEquivalence.simplexBoundary l ↔ h x ∈ Cube.boundary (Fin l) := by
  obtain ⟨e₁, he₁⟩ := WeakEquivalence.exists_simplex_homeomorph_ball l
  let ℓ : Fin l ⊕ Fin l → (Fin l → ℝ) → ℝ := Sum.elim (fun i y => y i) fun i y => 1 - y i
  obtain ⟨e₂, he₂⟩ := WeakEquivalence.exists_homeomorph_ball_of_affine ℓ
    (fun j => by cases j <;> simp only [ℓ, Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    (fun j y z a b hab => by
      cases j
      · simp [ℓ]
      · simp [ℓ]
        linear_combination (-1 : ℝ) * hab)
    (fun _ => 1 / 2) (fun j => by cases j <;> norm_num [ℓ])
    ((Metric.isBounded_Icc (0 : Fin l → ℝ) 1).subset fun y hy =>
      ⟨fun i => hy (Sum.inl i), fun i => sub_nonneg.1 (hy (Sum.inr i))⟩)
  let φ : {y | ∀ j, 0 ≤ ℓ j y} ≃ₜ (Fin l → I) :=
    { toFun := fun y i => ⟨y.1 i, y.2 (Sum.inl i), sub_nonneg.1 (y.2 (Sum.inr i))⟩
      invFun := fun u => ⟨fun i => u i, fun j => by
        cases j
        · exact (u _).2.1
        · exact sub_nonneg.2 (u _).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  refine ⟨e₁.trans (e₂.symm.trans φ), fun x => ?_⟩
  rw [he₁ x, ← e₂.apply_symm_apply (e₁ x), ← he₂ (e₂.symm (e₁ x))]
  change _ ↔ φ (e₂.symm (e₁ x)) ∈ Cube.boundary (Fin l)
  refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · cases j with
    | inl i => exact ⟨i, Or.inl (Subtype.ext hj)⟩
    | inr i => exact ⟨i, Or.inr (Subtype.ext (sub_eq_zero.1 hj).symm)⟩
  · rcases hi with h | h
    · exact ⟨Sum.inl i, congrArg Subtype.val h⟩
    · exact ⟨Sum.inr i, sub_eq_zero.2 (congrArg Subtype.val h).symm⟩

variable {V A B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace A] [TopologicalSpace B] {l : ℕ}

/-- **Lifts over fibrewise retracts.** A map with cube lifts lifts maps of a fibrewise retract of an
open set over a simplex, extending a lift given over the boundary of the simplex. -/
theorem HasCubeLifts.exists_lift_retract {p : C(A, B)} (hp : HasCubeLifts p)
    {S U : Set (V × stdSimplex ℝ (Fin (l + 1)))} {r : V × stdSimplex ℝ (Fin (l + 1)) → V}
    (hU : IsOpen U) (hSU : S ⊆ U) (hr : ContinuousOn r U) (hrS : ∀ x ∈ U, (r x, x.2) ∈ S)
    (hrid : ∀ x ∈ S, r x = x.1) (g : C(S, B))
    (g₀ : C({q : S // q.1.2 ∈ WeakEquivalence.simplexBoundary l}, A))
    (h₀ : ∀ q, p (g₀ q) = g q.1) : ∃ c : C(S, A), (∀ q, c q.1 = g₀ q) ∧ ∀ q, p (c q) = g q := by
  classical
  rcases isEmpty_or_nonempty S with he | ⟨⟨q₁⟩⟩
  · exact ⟨⟨fun q => isEmptyElim q, continuous_of_discreteTopology⟩, fun q => isEmptyElim q.1,
      fun q => isEmptyElim q⟩
  obtain ⟨a₁⟩ := hp.nonempty (g q₁)
  -- coordinates on `V` times the cube
  obtain ⟨h, hh⟩ := exists_simplex_homeomorph_cube l
  let M := Module.finrank ℝ V
  let φ : V ≃L[ℝ] Fin M → ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [M])
  let pt (x : Fin (M + l) → ℝ) : V × stdSimplex ℝ (Fin (l + 1)) :=
    (φ.symm fun i => x (Fin.castAdd l i),
      h.symm fun i => projIcc 0 1 zero_le_one (x (Fin.natAdd M i)))
  have hpt : Continuous pt := (φ.symm.continuous.comp (by fun_prop)).prodMk
    (h.symm.continuous.comp (continuous_pi fun i => continuous_projIcc.comp (continuous_apply _)))
  let enc (u : V × stdSimplex ℝ (Fin (l + 1))) : Fin (M + l) → ℝ :=
    Fin.append (φ u.1) fun i => (h u.2 i : ℝ)
  have henc : Continuous enc := continuous_pi fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [enc, Fin.append_left]
      exact (continuous_apply i).comp (φ.continuous.comp continuous_fst)
    · simp only [enc, Fin.append_right]
      exact continuous_subtype_val.comp ((continuous_apply i).comp
        (h.continuous.comp continuous_snd))
  have hptenc (u) : pt (enc u) = u := by
    refine Prod.ext ?_ ?_
    · simp only [pt, enc, Fin.append_left]
      exact φ.symm_apply_apply _
    · simp only [pt, enc, Fin.append_right, projIcc_val]
      exact h.symm_apply_apply _
  let Q : Set (Fin (M + l) → ℝ) := unitSlab (Fin.natAdd M : Fin l → _)
  let A₀ : Set (Fin (M + l) → ℝ) := unitSides (Fin.natAdd M : Fin l → _)
  let O : Set (Fin (M + l) → ℝ) := pt ⁻¹' U
  have hmem : ∀ x ∈ O, (r (pt x), (pt x).2) ∈ S := fun x hx => hrS _ hx
  have hside : ∀ x ∈ A₀, (pt x).2 ∈ WeakEquivalence.simplexBoundary l := fun x hx => by
    rw [hh, h.apply_symm_apply]
    obtain ⟨i, hi | hi⟩ := hx.2
    · exact ⟨i, .inl (by simp only [hi, projIcc_left]; rfl)⟩
    · exact ⟨i, .inr (by simp only [hi, projIcc_right]; rfl)⟩
  have hret : ContinuousOn (fun x => (r (pt x), (pt x).2)) O :=
    (hr.comp hpt.continuousOn fun x hx => hx).prodMk (continuous_snd.comp hpt).continuousOn
  let b (x : Fin (M + l) → ℝ) : B := if hx : x ∈ O then g ⟨_, hmem x hx⟩ else g q₁
  let a (x : Fin (M + l) → ℝ) : A :=
    if hx : x ∈ O ∧ (pt x).2 ∈ WeakEquivalence.simplexBoundary l then
      g₀ ⟨⟨_, hmem x hx.1⟩, hx.2⟩
    else a₁
  have hb : ContinuousOn b (Q ∩ O) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (g.continuous.comp ((hret.comp_continuous continuous_subtype_val
      fun x => x.2.2).subtype_mk fun x => hmem x.1 x.2.2)).congr fun x => ?_
    simp only [domRestrict_apply, b, dif_pos x.2.2]
    rfl
  have ha : IsLift p b (A₀ ∩ O) a := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (g₀.continuous.comp (((hret.comp_continuous continuous_subtype_val fun x =>
        x.2.2).subtype_mk fun x => hmem x.1 x.2.2).subtype_mk fun x => hside x.1 x.2.1)).congr
          fun x => ?_
      simp only [domRestrict_apply, a, dif_pos (And.intro x.2.2 (hside x.1 x.2.1))]
      rfl
    · simp only [Function.comp_apply, a, b, dif_pos hx.2,
        dif_pos (And.intro hx.2 (hside x hx.1))]
      exact h₀ _
  obtain ⟨c, hc, hca⟩ := hp.exists_lift_inter (Q := Q) (isCubical_unitSlab _)
    (isCubical_unitSides _) inter_subset_left (hU.preimage hpt) hb ha
  -- back on the retract
  have hqQ (q : S) : enc q.1 ∈ Q ∩ O := ⟨fun i => by
    simp only [enc, Fin.append_right]
    exact (h _ i).2, show pt (enc q.1) ∈ U from (hptenc _).symm ▸ hSU q.2⟩
  have hback (q : S) : (r (pt (enc q.1)), (pt (enc q.1)).2) = q.1 := by
    rw [hptenc, hrid _ q.2]
  refine ⟨⟨fun q => c (enc q.1), hc.1.comp_continuous (henc.comp continuous_subtype_val) hqQ⟩,
    fun q => ?_, fun q => ?_⟩
  · have hA : enc q.1.1 ∈ A₀ := by
      obtain ⟨i, hi⟩ := (hh _).1 q.2
      refine ⟨(hqQ q.1).1, i, ?_⟩
      simp only [enc, Fin.append_right]
      exact hi.imp (congrArg Subtype.val) (congrArg Subtype.val)
    change c (enc q.1.1) = g₀ q
    rw [hca ⟨hA, (hqQ q.1).2⟩]
    simp only [a, dif_pos (And.intro (hqQ q.1).2 (hside _ hA))]
    exact congrArg g₀ (Subtype.ext (Subtype.ext (hback q.1)))
  · refine (hc.2 (hqQ q)).trans ?_
    simp only [b, dif_pos (hqQ q).2]
    exact congrArg g (Subtype.ext (hback q))

end CobordismProgram.BaseChange
