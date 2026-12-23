/-
Every planar tangle code presents a tangle.
-/
import Canon.Lemmas.Checks.PlanarTangleCode.Relabel

/-!
# Components without crossings

The tangle drawn from a planar code may have more or fewer components without crossings than the
code says.  Such components are left out, and round circles are put beside the rest.

## Main results

* `Checks.PlanarTangleCode.exists_presents_withLoops_zero`: components without crossings are left
  out.
* `Checks.PlanarTangleCode.exists_presents_withLoops_succ`: one more is added.
* `Checks.PlanarTangleCode.exists_presents`: a planar code, with any orientation, presents a tangle.
-/

open Set TangleB Sum

namespace Checks.PlanarTangleCode

variable {a b k l l' : ℕ}

/-! ### Leaving out components without crossings -/

/-- A tangle with some of its closed components only. -/
def keepCircles (T : TangleB k l) {e : Fin l' → Fin l} (he : Function.Injective e) :
    TangleB k l' :=
  { T with
    circle := fun j => T.circle (e j)
    circle_contDiff := fun _ => T.circle_contDiff _
    circle_periodic := fun _ => T.circle_periodic _
    circle_deriv_ne_zero := fun _ => T.circle_deriv_ne_zero _
    circle_injective := fun _ _ t ht t' ht' h =>
      (T.circle_injective _ _ t ht t' ht' h).imp (fun h => he h) id
    arc_ne_circle := fun i _ => T.arc_ne_circle i _
    circle_mem_openBox := fun _ => T.circle_mem_openBox _ }

/-- The components that are kept. -/
theorem curve_keepCircles (T : TangleB k l) {e : Fin l' → Fin l} (he : Function.Injective e)
    (y : Fin k ⊕ Fin l') : (keepCircles T he).curve y = T.curve (Sum.map id e y) := by
  cases y <;> rfl

/-- The diagram is in generic position again. -/
theorem hasGenericProjection_keepCircles {T : TangleB k l} (hT : T.HasGenericProjection)
    {e : Fin l' → Fin l} (he : Function.Injective e) : (keepCircles T he).HasGenericProjection := by
  refine hT.of_jets fun j hj => ⟨j, ?_, 1, one_ne_zero, by rw [one_smul]⟩
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨i, t, rfl⟩
  exacts [Or.inl ⟨i, t, ht, rfl⟩, Or.inr ⟨e i, t, rfl⟩]

/-- No crossing is lost if all the components with crossings are kept. -/
theorem crossings_keepCircles {T : TangleB k l} {e : Fin l' → Fin l} (he : Function.Injective e)
    (h : ∀ j t, proj (T.circle j t) ∈ T.crossings → ∃ i, e i = j) :
    (keepCircles T he).crossings = T.crossings := by
  have hsub : ∀ p ∈ (keepCircles T he).carrier, p ∈ T.carrier := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨e i, t, rfl⟩)
  have hsup : ∀ p ∈ T.carrier, proj p ∈ T.crossings → p ∈ (keepCircles T he).carrier := by
    rintro p (hp | hp) hc
    · exact Or.inl hp
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨i, rfl⟩ := h j t hc
      exact Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩)
  ext c
  constructor
  · rintro ⟨p, hp, q, hq, hne, h1, h2⟩
    exact ⟨p, hsub p hp, q, hsub q hq, hne, h1, h2⟩
  · rintro ⟨p, hp, q, hq, hne, h1, h2⟩
    have hc : c ∈ T.crossings := ⟨p, hp, q, hq, hne, h1, h2⟩
    exact ⟨p, hsup p hp (h1 ▸ hc), q, hsup q hq (h2 ▸ hc), hne, h1, h2⟩

/-- **The components without crossings can be left out.** -/
theorem exists_presents_withLoops_zero {P : RawPD a b} {o : P.Orientation} {T : TangleB k l} {m : ℕ}
    (h : (withLoops P m).Presents (withLoopsOrientation o m) T) :
    ∃ (l' : ℕ) (T' : TangleB k l'), (withLoops P 0).Presents (withLoopsOrientation o 0) T' := by
  classical
  obtain ⟨hT, comp, par, hm⟩ := h
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃, -⟩ := id hm
  obtain ⟨l', ⟨f⟩⟩ : ∃ l', Nonempty ({j // ∃ t, proj (T.circle j t) ∈ T.crossings} ≃ Fin l') :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨e, he, hcr, hcr'⟩ : ∃ e : Fin l' → Fin l, Function.Injective e ∧
      (∀ j t, proj (T.circle j t) ∈ T.crossings → ∃ i, e i = j) ∧
      ∀ i, ∃ t, proj (T.circle (e i) t) ∈ T.crossings :=
    ⟨fun i => (f.symm i).1, Subtype.val_injective.comp f.symm.injective,
      fun j t h => ⟨f ⟨j, t, h⟩, by simp⟩, fun i => (f.symm i).2⟩
  have hc := crossings_keepCircles he hcr
  have hinj : Function.Injective (Sum.map id e : Fin k ⊕ Fin l' → Fin k ⊕ Fin l) :=
    Function.injective_id.sumMap he
  have hex : ∀ d, ∃ y : Fin k ⊕ Fin l', Sum.map id e y = comp d := by
    rintro (x | i | i)
    · have hx := hm.proj_markPoint_mem_crossings x
      unfold RawPD.markPoint at hx
      generalize comp (inl x) = y at hx ⊢
      rcases y with i | j
      · exact ⟨inl i, rfl⟩
      · obtain ⟨i, rfl⟩ := hcr j _ hx
        exact ⟨inr i, rfl⟩
    · obtain ⟨x, h1, -⟩ := m₇ i
      exact ⟨inl x.1, h1.symm⟩
    · obtain ⟨x, h1, -⟩ := m₁₀ i
      exact ⟨inl x.1, h1.symm⟩
  choose comp' hcomp' using hex
  have hcurve : ∀ d, T.curve (comp d) = (keepCircles T he).curve (comp' d) := fun d => by
    rw [curve_keepCircles, hcomp']
  simp only [hcurve, ← hc] at m₃ m₄ m₅ m₆ m₈ m₉ m₁₁ m₁₂ m₁₃
  refine ⟨l', keepCircles T he, hasGenericProjection_keepCircles hT he, comp', par, fun x =>
    ⟨hinj ((hcomp' _).trans ((m₁ x).1.trans (hcomp' _).symm)), (m₁ x).2⟩, m₂, m₃, m₄, m₅, m₆,
    fun i => ?_, m₈, m₉, fun i => ?_, m₁₁, m₁₂, fun d hd => ?_, ?_⟩
  · obtain ⟨x, h1, h2⟩ := m₇ i
    exact ⟨x, hinj ((hcomp' _).trans h1), h2⟩
  · obtain ⟨x, h1, h2⟩ := m₁₀ i
    exact ⟨x, hinj ((hcomp' _).trans h1), h2⟩
  · obtain ⟨δ, hδ, h1, h2, h3⟩ := m₁₃ d hd
    exact ⟨δ, hδ, hinj ((hcomp' _).trans (h1.trans (hcomp' d).symm)), (sameParam_map id e _ _ _).1
      ((congrArg (fun y => SameParam y _ _) (hcomp' d)).mpr h2), h3⟩
  · have : IsEmpty {j // ∀ t,
        proj ((keepCircles T he).circle j t) ∉ (keepCircles T he).crossings} :=
      ⟨fun ⟨j, hj⟩ => by
        obtain ⟨t, ht⟩ := hcr' j
        rw [← hc] at ht
        exact hj t ht⟩
    exact Nat.card_of_isEmpty.symm

/-! ### Adding round circles -/

/-- The code of a circle. -/
def circleCode : RawPD 0 0 where
  numCrossings := 0
  edge := id
  edge_edge _ := rfl
  edge_ne := by decide
  oddOver _ := true
  loops := 1

/-- The circle with one of its directions. -/
def circleOrientation : circleCode.Orientation where
  out _ := true
  out_edge := by
    show ∀ d : (Fin 0 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0), _
    decide
  out_opp := fun x => x.1.elim0
  loopDir _ := true

/-- The code of a circle is the code of a round circle. -/
theorem exists_presents_circleCode :
    ∃ T : TangleB 0 1, circleCode.Presents circleOrientation T ∧ T.height = 1 := by
  have h₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have h₁ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have h₂ : (1 / 2 + 1 / 4 : ℝ) < 1 := by norm_num
  have hc := crossings_roundCircle 1 1 (1 / 2) (1 / 2) (1 / 4) h₀ h₁ h₂ h₁ h₂
  have hd : IsEmpty circleCode.Dart :=
    ⟨fun d => d.elim (fun x => x.1.elim0) fun p => p.elim Fin.elim0 Fin.elim0⟩
  refine ⟨roundCircle 1 1 (1 / 2) (1 / 2) (1 / 4) h₀ h₁ h₂ h₁ h₂,
    ⟨hasGenericProjection_roundCircle _ _ _ _ _ _ _ _ _ _, hd.elim, hd.elim, fun x => x.1.elim0,
      hd.elim, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_, fun i => i.elim0,
      fun i => i.elim0, fun x => x.1.elim0, fun i => i.elim0, fun i => i.elim0, fun x => x.1.elim0,
      hd.elim, ?_⟩, rfl⟩
  · rw [hc]
    exact ⟨fun c => c.elim0, fun c => c.elim0, fun x hx => hx.elim⟩
  · rw [hc]
    simp [circleCode]

/-- **A component without crossings can be added.** -/
theorem exists_presents_withLoops_succ {P : RawPD a b} {o : P.Orientation} {T : TangleB k l} {m : ℕ}
    (h : (withLoops P m).Presents (withLoopsOrientation o m) T) :
    ∃ (k' l' : ℕ) (T' : TangleB k' l'),
      (withLoops P (m + 1)).Presents (withLoopsOrientation o (m + 1)) T' := by
  obtain ⟨S, hS, hS', -⟩ := h.exists_integer_ends
  obtain ⟨C, hC, hC'⟩ := exists_presents_circleCode
  have hplace : ∀ d : P.Dart, besidePlace (withLoops P m) circleCode
      (RawPD.dartMap (D := withLoops P (m + 1)) (D' := beside (withLoops P m) circleCode)
        (Equiv.refl (Fin P.numCrossings)) (fun _ => 0) d) = inl d := by
    rintro (⟨c, i⟩ | i | i)
    · refine (besidePlace_left (P₁ := withLoops P m) (P₂ := circleCode) c (i + 0)).trans ?_
      rw [add_zero]
      rfl
    · exact besidePlace_bot_left (P₁ := withLoops P m) (P₂ := circleCode) i
    · exact besidePlace_top_left (P₁ := withLoops P m) (P₂ := circleCode) i
  refine ⟨_, _, _, presents_of_isoCarrying (presents_beside hS hC (hS'.trans hC'.symm))
    ⟨rfl, Equiv.refl (Fin P.numCrossings), fun _ => 0, fun d => ?_, fun x => ?_, fun d => ?_⟩⟩
  · exact (besideDart _ _ _ _ _ _).symm.injective ((besidePlace_edge _).trans
      ((congrArg (Sum.map _ _) (hplace d)).trans (hplace (P.edge d)).symm))
  · show (decide (x.2 + 0 = 1 ∨ x.2 + 0 = 3) ==
      Fin.append P.oddOver circleCode.oddOver (Fin.castAdd 0 x.1)) = _
    rw [add_zero]
    exact congrArg _ (Fin.append_left P.oddOver circleCode.oddOver x.1)
  · exact congrArg (Sum.elim o.out circleOrientation.out) (hplace d)

/-- **A planar code, with any orientation, presents a tangle.** -/
theorem exists_presents {P : RawPD a b} (hP : P.IsPlanar) (o : P.Orientation) :
    ∃ (k l : ℕ) (T : TangleB k l), P.Presents o T := by
  obtain ⟨m, k, l, T, hT⟩ := exists_presents_withLoops hP o
  obtain ⟨l, T, hT⟩ := exists_presents_withLoops_zero hT
  have h : ∀ m, ∃ (k l : ℕ) (T : TangleB k l),
      (withLoops P m).Presents (withLoopsOrientation o m) T := by
    intro m
    induction m with
    | zero => exact ⟨k, l, T, hT⟩
    | succ m ih =>
      obtain ⟨k, l, T, hT⟩ := ih
      exact exists_presents_withLoops_succ hT
  exact h P.loops

end Checks.PlanarTangleCode
