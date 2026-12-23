import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CircleShedding
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StackedDiagram

/-!
# Stacks exist that shed a circle

Let a diagram shed a circle for a second one whose arcs have the same ends. A further diagram
stacked onto both, above or below, gives diagrams that do so again: the pieces of the stack with
the circle are linked as those of the stack without it, and the circle is a piece of its own.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Linkage.adjoinCircle`: linked lists with a circle more.
* `FiniteTypeFoundations.ShedsCircle.exists_stack_above`, `exists_stack_below`: the stacks.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

namespace QTangleDecomposition

variable {X Y Z X' : Type} {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c : X → List (Y ⊕ Z)}

/-- A stack with its components renamed is a stack. -/
theorem IsStack.renamed (h : D.IsStack A B c) (e : X ≃ X') :
    (D.renamed e).IsStack A B fun x => c (e.symm x) :=
  ⟨h.levels, h.top, h.middle, h.bottom,
    ⟨⟨fun _ => h.joining.toIsCutting.nodup _,
      fun _ _ hne => h.joining.toIsCutting.disjoint _ _ (e.symm.injective.ne hne),
      fun t => by
        obtain ⟨x, hx⟩ := h.joining.toIsCutting.cover t
        exact ⟨e x, by simpa using hx⟩⟩, fun x => h.joining.kind (e.symm x)⟩,
    fun x => h.walk (e.symm x)⟩

variable {Y₂ Z₂ : Type} {A₂ : QTangleDecomposition Y₂} {B₂ : QTangleDecomposition Z₂} {closed : X → Bool}

/-- **Linked lists with a circle more.** The pieces `η` of two further diagrams link as the old
ones, and one further piece `t₀` is a circle. -/
theorem Linkage.adjoinCircle (h : Linkage A B closed c) (η : Y ⊕ Z → Y₂ ⊕ Z₂) (t₀ : Y₂ ⊕ Z₂)
    (hη : Function.Injective η) (hne : ∀ t, η t ≠ t₀) (hcov : ∀ u, u = t₀ ∨ ∃ t, η t = u)
    (ht₀ : Sum.elim A₂.closed B₂.closed t₀ = true)
    (hcl : ∀ t, Sum.elim A₂.closed B₂.closed (η t) = Sum.elim A.closed B.closed t)
    (hlink : ∀ t t', Link A B t t' → Link A₂ B₂ (η t) (η t'))
    (hstart : ∀ t, StartsOutside A B t → StartsOutside A₂ B₂ (η t))
    (hend : ∀ t, EndsOutside A B t → EndsOutside A₂ B₂ (η t)) :
    Linkage A₂ B₂ (Sum.elim closed fun _ : Fin 1 => true)
      (Sum.elim (fun x => (c x).map η) fun _ => [t₀]) := by
  have hne' : ∀ z, Sum.elim (fun x => (c x).map η) (fun _ : Fin 1 => [t₀]) z ≠ [] := by
    rintro (x | i) <;> simp [h.ne_nil]
  refine ⟨⟨⟨?_, ?_, fun u => ?_⟩, ?_⟩, hne', ?_, ?_, ?_⟩
  · rintro (x | i)
    · exact (h.joining.toIsCutting.nodup x).map hη
    · exact List.nodup_singleton _
  · rintro (x | i) (y | j) hxy t ht ht'
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact h.joining.toIsCutting.disjoint x y (fun e => hxy (congrArg Sum.inl e)) hs
        ((List.mem_map_of_injective hη).mp ht')
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht
      exact hne s (List.mem_singleton.mp ht')
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht'
      exact hne s (List.mem_singleton.mp ht)
    · exact hxy (congrArg Sum.inr (Subsingleton.elim i j))
  · rcases hcov u with rfl | ⟨t, rfl⟩
    · exact ⟨.inr 0, List.mem_singleton_self _⟩
    · obtain ⟨x, hx⟩ := h.joining.toIsCutting.cover t
      exact ⟨.inl x, List.mem_map_of_mem hx⟩
  · rintro (x | i)
    · rcases h.joining.kind x with ⟨t, ht, e, e'⟩ | ⟨he, e'⟩
      · exact Or.inl ⟨η t, by simp [ht], by simpa [skeletonKinds, hcl] using e, e'⟩
      · refine Or.inr ⟨fun u hu => ?_, e'⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        simpa [skeletonKinds, hcl] using he t ht
    · exact Or.inl ⟨t₀, rfl, by simp [skeletonKinds, ht₀], by simp [skeletonKinds]⟩
  · rintro (x | i)
    · exact List.isChain_map _ |>.mpr ((h.chain x).imp fun _ _ => hlink _ _)
    · exact List.isChain_singleton _
  · rintro (x | i) hx
    · simp only [Sum.elim_inl, List.head_map, List.getLast_map]
      exact ⟨hstart _ (h.arc x hx).1, hend _ (h.arc x hx).2⟩
    · simp at hx
  · rintro (x | i) hx
    · rcases h.circle x hx with ⟨t, ht, e⟩ | hl
      · exact Or.inl ⟨η t, by simp [ht], (hcl t).trans e⟩
      · refine Or.inr ?_
        simp only [Sum.elim_inl, List.head_map, List.getLast_map]
        exact hlink _ _ hl
    · exact Or.inl ⟨t₀, rfl, ht₀⟩

end QTangleDecomposition

open QTangleDecomposition

/-- The arcs of `D`, a diagram with one component more than `D'`, have the ends of those of
`D'`. -/
def SameEnds {X : Type} (D : QTangleDecomposition (X ⊕ Fin 1)) (D' : QTangleDecomposition X) : Prop :=
  ∀ x, D'.closed x = false →
    D.entryPlace (.inl x) = D'.entryPlace x ∧ D.exitPlace (.inl x) = D'.exitPlace x

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  {Φ : CompletedChordAlgebra ℚ (Fin 3)} {ε : ℤ} {A : QTangleDecomposition (X ⊕ Fin 1)}
  {A' : QTangleDecomposition X}

/-- **A diagram above a shedding.** -/
theorem ShedsCircle.exists_stack_above (h : ShedsCircle Φ ε 0 A A') (hG : IsGroupLike Φ)
    (hends : SameEnds A A') (ht : A.top = A'.top) (hb : A.bottom = A'.bottom)
    (U : QTangleDecomposition W) (hm : U.bottom = A.top) :
    ∃ (n : ℕ) (T : QTangleDecomposition (Fin n ⊕ Fin 1)) (T' : QTangleDecomposition (Fin n)),
      ShedsCircle Φ ε 0 T T' ∧ SameEnds T T' ∧ T.slabWord = A.slabWord ++ U.slabWord ∧
      T'.slabWord = A'.slabWord ++ U.slabWord ∧ T.top = U.top ∧ T'.top = U.top ∧
      T.bottom = A.bottom ∧ T'.bottom = A.bottom := by
  obtain ⟨n, T', c', hc', hw', ht', hb'⟩ := exists_stack U A' (hm.trans ht)
  obtain ⟨m, E, c, hc, hw, htE, hbE⟩ := exists_stack U A hm
  have hA : ∀ x, A.closed (.inl x) = A'.closed x := fun x => by rw [h.closed]; rfl
  have hL := hc'.linkage.adjoinCircle (A₂ := U) (B₂ := A) (Sum.map id Sum.inl) (.inr (.inr 0))
    (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩)
    (by rintro (w | x) <;> simp)
    (by
      rintro (w | (x | i))
      · exact Or.inr ⟨.inl w, rfl⟩
      · exact Or.inr ⟨.inr x, rfl⟩
      · exact Or.inl (by rw [Subsingleton.elim i 0]))
    (by simp [h.closed])
    (by rintro (w | x) <;> simp [hA])
    (by
      rintro (w | x) (w' | x') hl
      · exact hl.elim
      · obtain ⟨hw, hx, i, hi, hi'⟩ := hl
        exact ⟨hw, (hA x').trans hx, i, hi, (hends x' hx).1.trans hi'⟩
      · obtain ⟨hw, hx, i, hi, hi'⟩ := hl
        exact ⟨hw, (hA x).trans hx, i, (hends x hx).2.trans hi, hi'⟩
      · exact hl.elim)
    (by
      rintro (w | x) ⟨hx, hx'⟩
      · exact ⟨hx, hx'⟩
      · exact ⟨(hA x).trans hx, by rw [(hends x hx).1]; exact hx'⟩)
    (by
      rintro (w | x) ⟨hx, hx'⟩
      · exact ⟨hx, hx'⟩
      · exact ⟨(hA x).trans hx, by rw [(hends x hx).2]; exact hx'⟩)
  obtain ⟨π, hs, hπ⟩ := hc.exists_pieces hL
  have hs₂ := hs.renamed π.symm
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at hs₂
  have hcl : (E.renamed π.symm).closed = Sum.elim T'.closed fun _ => true :=
    funext fun w => (hπ w).1
  refine ⟨n, E.renamed π.symm, T', h.stack_above hG hcl hc'.toIsStack ?_, fun x hx => ?_, hw, hw',
    htE, ht', hbE, hb'.trans hb.symm⟩
  · rwa [show (fun i : Fin 1 => [(Sum.inr (Sum.inr i) : W ⊕ (X ⊕ Fin 1))]) =
      fun _ => [Sum.inr (Sum.inr 0)] from funext fun i => by rw [Subsingleton.elim i 0]]
  · obtain ⟨he, he'⟩ := (hπ (.inl x)).2 hx
    have hren : (E.renamed π.symm).entryPlace (.inl x) = E.entryPlace (π (.inl x)) ∧
        (E.renamed π.symm).exitPlace (.inl x) = E.exitPlace (π (.inl x)) := by
      simp [entryPlace, exitPlace, QTangleDecomposition.renamed, QTangleDecomposition.isUp]
    rw [hren.1, hren.2, he, he', hc'.entry x hx, hc'.exit x hx]
    simp only [Sum.elim_inl, List.head_map, List.getLast_map]
    have hh := (hc'.linkage.arc x hx).1
    have hl := (hc'.linkage.arc x hx).2
    generalize (c' x).head _ = a at hh ⊢
    generalize (c' x).getLast _ = b at hl ⊢
    refine ⟨?_, ?_⟩
    · rcases a with w | y
      · rfl
      · exact (hends y hh.1).1
    · rcases b with w | y
      · rfl
      · exact (hends y hl.1).2

/-- **A diagram below a shedding.** -/
theorem ShedsCircle.exists_stack_below (h : ShedsCircle Φ ε 0 A A') (hG : IsGroupLike Φ)
    (hends : SameEnds A A') (ht : A.top = A'.top) (hb : A.bottom = A'.bottom)
    (U : QTangleDecomposition W) (hm : A.bottom = U.top) :
    ∃ (n : ℕ) (T : QTangleDecomposition (Fin n ⊕ Fin 1)) (T' : QTangleDecomposition (Fin n)),
      ShedsCircle Φ ε 0 T T' ∧ SameEnds T T' ∧ T.slabWord = U.slabWord ++ A.slabWord ∧
      T'.slabWord = U.slabWord ++ A'.slabWord ∧ T.top = A.top ∧ T'.top = A.top ∧
      T.bottom = U.bottom ∧ T'.bottom = U.bottom := by
  obtain ⟨n, T', c', hc', hw', ht', hb'⟩ := exists_stack A' U (hb.symm.trans hm)
  obtain ⟨m, E, c, hc, hw, htE, hbE⟩ := exists_stack A U hm
  have hA : ∀ x, A.closed (.inl x) = A'.closed x := fun x => by rw [h.closed]; rfl
  have hL := hc'.linkage.adjoinCircle (A₂ := A) (B₂ := U) (Sum.map Sum.inl id) (.inl (.inr 0))
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩)
    (by rintro (w | x) <;> simp)
    (by
      rintro ((x | i) | w)
      · exact Or.inr ⟨.inl x, rfl⟩
      · exact Or.inl (by rw [Subsingleton.elim i 0])
      · exact Or.inr ⟨.inr w, rfl⟩)
    (by simp [h.closed])
    (by rintro (x | w) <;> simp [hA])
    (by
      rintro (x | w) (x' | w') hl
      · exact hl.elim
      · obtain ⟨hx, hw, i, hi, hi'⟩ := hl
        exact ⟨(hA x).trans hx, hw, i, (hends x hx).2.trans hi, hi'⟩
      · obtain ⟨hx, hw, i, hi, hi'⟩ := hl
        exact ⟨(hA x').trans hx, hw, i, hi, (hends x' hx).1.trans hi'⟩
      · exact hl.elim)
    (by
      rintro (x | w) ⟨hx, hx'⟩
      · exact ⟨(hA x).trans hx, by rw [(hends x hx).1]; exact hx'⟩
      · exact ⟨hx, hx'⟩)
    (by
      rintro (x | w) ⟨hx, hx'⟩
      · exact ⟨(hA x).trans hx, by rw [(hends x hx).2]; exact hx'⟩
      · exact ⟨hx, hx'⟩)
  obtain ⟨π, hs, hπ⟩ := hc.exists_pieces hL
  have hs₂ := hs.renamed π.symm
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at hs₂
  have hcl : (E.renamed π.symm).closed = Sum.elim T'.closed fun _ => true :=
    funext fun w => (hπ w).1
  refine ⟨n, E.renamed π.symm, T', h.stack_below hG hcl hc'.toIsStack ?_, fun x hx => ?_, hw, hw',
    htE, ht'.trans ht.symm, hbE, hb'⟩
  · rwa [show (fun i : Fin 1 => [(Sum.inl (Sum.inr i) : (X ⊕ Fin 1) ⊕ W)]) =
      fun _ => [Sum.inl (Sum.inr 0)] from funext fun i => by rw [Subsingleton.elim i 0]]
  · obtain ⟨he, he'⟩ := (hπ (.inl x)).2 hx
    have hren : (E.renamed π.symm).entryPlace (.inl x) = E.entryPlace (π (.inl x)) ∧
        (E.renamed π.symm).exitPlace (.inl x) = E.exitPlace (π (.inl x)) := by
      simp [entryPlace, exitPlace, QTangleDecomposition.renamed, QTangleDecomposition.isUp]
    rw [hren.1, hren.2, he, he', hc'.entry x hx, hc'.exit x hx]
    simp only [Sum.elim_inl, List.head_map, List.getLast_map]
    have hh := (hc'.linkage.arc x hx).1
    have hl := (hc'.linkage.arc x hx).2
    generalize (c' x).head _ = a at hh ⊢
    generalize (c' x).getLast _ = b at hl ⊢
    refine ⟨?_, ?_⟩
    · rcases a with y | w
      · exact (hends y hh.1).1
      · rfl
    · rcases b with y | w
      · exact (hends y hl.1).2
      · rfl

end FiniteTypeFoundations

end
