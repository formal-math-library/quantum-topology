import Canon.FiniteTypeFoundations.LMOFunctor.Closed
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.ConnSum
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Series of trivalent graphs form a subalgebra

Reading trivalent graphs among diagrams with coloured legs respects the disjoint union, the
change of colours and the extension of the coefficients.

## Main definitions and results

* `FiniteTypeFoundations.ofClosedHom C`: `JacobiSeries.ofClosed` as a map of algebras.
* `FiniteTypeFoundations.eq_ofClosed_iff`: the map takes each graph to itself, and is the only one.
* `FiniteTypeFoundations.ofClosed_injective`: without colours the map is one to one.
* `FiniteTypeFoundations.recolour_ofClosed`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable (C : Type)

/-- A disjoint union of trivalent graphs among diagrams with coloured legs. -/
theorem ofSpace_mul_empty (x y : Space ℚ Empty) :
    DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C) (x * y) =
      DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C) x *
        DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C) y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]
  | hof n G =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
    | hof m H =>
      rw [DiagramSpace.ofSpace_of, DiagramSpace.ofSpace_of, DiagramSpace.of_mul_of,
        ← Diagram.cls_fin, ← Diagram.cls_fin (R := ℚ) m H, Space.cls_mul_cls,
        DiagramSpace.ofSpace_cls, Diagram.closedSum, ← DiagramSpace.of_map (G.sum H)
          (Equiv.refl _) (Equiv.sumEmpty Empty Empty) (Sum.elim Empty.elim Empty.elim) Empty.elim
          (fun l => by rcases l with l | l <;> exact l.elim)]
      refine congrArg (fun D => DiagramSpace.of ℚ D Empty.elim) (Diagram.ext fun z => ?_)
      rcases z with ⟨v, i⟩ | l
      · rfl
      · exact l.elim

/-- Reading graphs without legs among diagrams with coloured legs, as a map of algebras. -/
def ofSpaceHom : Space ℚ Empty →ₐ[ℚ] DiagramSpace ℚ C :=
  AlgHom.ofLinearMap (DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C))
    (by
      rw [Space.one_def, DiagramSpace.ofSpace_cls, DiagramSpace.one_def,
        ← DiagramSpace.of_map (Diagram.nil (Fin 0) Empty) (Equiv.refl _)
          (Equiv.equivOfIsEmpty Empty (Fin 0)) Empty.elim Fin.elim0 (fun l => l.elim)]
      exact congrArg (fun G => DiagramSpace.of ℚ G Fin.elim0)
        (Diagram.ext fun z => by rcases z with ⟨v, -⟩ | l; exacts [v.elim0, l.elim0]))
    (ofSpace_mul_empty C)

/-- The map keeps the degree. -/
theorem ofSpaceHom_mem_degreePart {d : ℕ} {x : Space ℚ Empty}
    (hx : x ∈ Space.degreePart ℚ d) : ofSpaceHom C x ∈ DiagramSpace.degreePart ℚ C d :=
  ofSpace_mem_degreePart hx

/-- Reading series of trivalent graphs among series of diagrams, as a map of algebras. -/
def ofClosedHom : Space.Completed ℚ →ₐ[ℚ] JacobiSeries ℚ C :=
  GradedCompletion.map (ofSpaceHom C) fun _ _ hx => ofSpaceHom_mem_degreePart C hx

/-- It is the map of series. -/
theorem ofClosedHom_apply (x : Space.Completed ℚ) :
    ofClosedHom C x = JacobiSeries.ofClosed C x := by
  refine GradedCompletion.ext fun d => ?_
  rw [ofClosedHom, GradedCompletion.component_map, JacobiSeries.ofClosed]
  exact (GradedCompletion.component_mapL (𝒜 := Space.degreePart ℚ)
    (ℬ := DiagramSpace.degreePart ℚ C) _ (fun _ _ hx => ofSpace_mem_degreePart hx) d x).symm

variable {C} in
/-- **Trivalent graphs among the coloured diagrams**: `JacobiSeries.ofClosed` is the only linear
map of series that takes each trivalent graph to itself, as a diagram without legs, and that lowers
no degree. -/
theorem eq_ofClosed_iff {f : Space.Completed ℚ →ₗ[ℚ] JacobiSeries ℚ C} :
    f = JacobiSeries.ofClosed C ↔
      (∀ (d : ℕ) (G : Diagram (Fin (2 * d)) Empty),
        f (GradedCompletion.ofHomogeneous (Space.degreePart ℚ) d
            ⟨Space.of ℚ (2 * d) G, Space.of_mem_trivalentPart ℚ _ G⟩) =
          GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ C) d
            ⟨DiagramSpace.of ℚ G Empty.elim, DiagramSpace.of_mem_degreePart G _ (by simp)⟩) ∧
      ∀ d, ∀ x ∈ GradedCompletion.degreeGE (Space.degreePart ℚ) d,
        f x ∈ GradedCompletion.degreeGE (DiagramSpace.degreePart ℚ C) d := by
  have hof : ∀ d x, GradedCompletion.component (DiagramSpace.degreePart ℚ C) d
      (JacobiSeries.ofClosed C x) = DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C)
        (GradedCompletion.component (Space.degreePart ℚ) d x) := fun d x =>
    GradedCompletion.component_mapL _ _ d x
  have hge : ∀ d, ∀ x ∈ GradedCompletion.degreeGE (Space.degreePart ℚ) d,
      JacobiSeries.ofClosed C x ∈ GradedCompletion.degreeGE (DiagramSpace.degreePart ℚ C) d :=
    fun d x hx => GradedCompletion.mem_degreeGE.2 fun e he => by
      rw [hof, GradedCompletion.mem_degreeGE.1 hx e he, map_zero]
  have hG : ∀ (d : ℕ) (G : Diagram (Fin (2 * d)) Empty),
      JacobiSeries.ofClosed C (GradedCompletion.ofHomogeneous (Space.degreePart ℚ) d
          ⟨Space.of ℚ (2 * d) G, Space.of_mem_trivalentPart ℚ _ G⟩) =
        GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ C) d
          ⟨DiagramSpace.of ℚ G Empty.elim, DiagramSpace.of_mem_degreePart G _ (by simp)⟩ :=
    fun d G => GradedCompletion.ext fun e => by
      rw [hof, GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
      split_ifs
      · exact DiagramSpace.ofSpace_of _ _ G
      · exact map_zero _
  refine ⟨fun h => h ▸ ⟨hG, hge⟩, fun ⟨h, hf⟩ => sub_eq_zero.1 (LinearMap.ext fun x => ?_)⟩
  have hz : ∀ d a, (f - JacobiSeries.ofClosed C)
      (GradedCompletion.ofHomogeneous (Space.degreePart ℚ) d a) = 0 := fun d =>
    LinearMap.congr_fun (g := 0) (f := (f - JacobiSeries.ofClosed C) ∘ₗ
      GradedCompletion.ofHomogeneous (Space.degreePart ℚ) d) <|
        LinearMap.ext_on Submodule.span_span_coe_preimage <| by
          rintro ⟨-, -⟩ ⟨G, rfl⟩
          exact sub_eq_zero.2 ((h d G).trans (hG d G).symm)
  refine GradedCompletion.ext fun d => ?_
  have key : x - ∑ e ∈ Finset.range (d + 1), GradedCompletion.ofHomogeneous (Space.degreePart ℚ) e
      ⟨GradedCompletion.component _ e x, GradedCompletion.component_mem e x⟩ ∈
        GradedCompletion.degreeGE (Space.degreePart ℚ) (d + 1) :=
    GradedCompletion.mem_degreeGE.2 fun e he => by
      rw [map_sub, map_sum, Finset.sum_eq_single_of_mem e (Finset.mem_range.2 he) fun i _ hi => by
        rw [GradedCompletion.component_ofHomogeneous, if_neg hi.symm],
        GradedCompletion.component_ofHomogeneous_self, sub_self]
  have h1 := GradedCompletion.mem_degreeGE.1 (sub_mem (hf _ _ key) (hge _ _ key)) d d.lt_succ_self
  rw [← LinearMap.sub_apply, map_sub, map_sum, Finset.sum_eq_zero fun e _ => hz e _, sub_zero] at h1
  exact h1

/-- Without colours, different sums of trivalent graphs stay different. -/
theorem ofSpace_injective [IsEmpty C] :
    Function.Injective (DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C)) := by
  let e : ∀ {L : Type}, (L → C) → (L ≃ Empty) := fun col =>
    haveI := Function.isEmpty col
    Equiv.equivOfIsEmpty _ _
  refine Function.LeftInverse.injective (g := DiagramSpace.lift
    (fun L _ _ col => Space.relabelLegs ℚ (e col)) fun L L' _ _ _ _ f col x => ?_) fun x => ?_
  · rw [Space.relabelLegs_relabelLegs]
    exact congrArg (fun f => Space.relabelLegs ℚ f x) (Subsingleton.elim _ _)
  · induction x using Space.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
    | hof n G =>
      rw [DiagramSpace.ofSpace_of, DiagramSpace.lift_of, Diagram.cls_fin,
        Subsingleton.elim (e Empty.elim) (Equiv.refl _), Space.relabelLegs_of,
        Diagram.relabelLegs, Diagram.legEquiv, Equiv.sumCongr_refl, Diagram.map_refl]

/-- Without colours, different series of trivalent graphs stay different. -/
theorem ofClosed_injective [IsEmpty C] : Function.Injective (JacobiSeries.ofClosed C) :=
  fun x y h => GradedCompletion.ext fun d => ofSpace_injective C (by
    simpa only [JacobiSeries.ofClosed, GradedCompletion.component_mapL] using
      congrArg (GradedCompletion.component _ d) h)

variable {C} {C' : Type}

/-- A change of colours keeps the series of trivalent graphs. -/
theorem recolour_ofClosed (u : C → C') (x : Space.Completed ℚ) :
    JacobiSeries.recolour ℚ u (JacobiSeries.ofClosed C x) = JacobiSeries.ofClosed C' x := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.ofClosed,
    JacobiSeries.ofClosed]
  refine Eq.trans (congrArg _ (GradedCompletion.component_mapL _ _ d x)) ?_
  refine Eq.trans ?_ (GradedCompletion.component_mapL _ _ d x).symm
  generalize GradedCompletion.component (Space.degreePart ℚ) d x = a
  induction a using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof n G =>
    rw [DiagramSpace.ofSpace_of, DiagramSpace.ofSpace_of, DiagramSpace.recolour_of]
    exact congrArg (DiagramSpace.of ℚ G) (funext fun l => l.elim)

end FiniteTypeFoundations

end
