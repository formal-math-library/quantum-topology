/-
A plane diagram with one more component, drawn apart from the others.
-/
import Canon.Diagram.Projection
import Canon.Diagram.SelfWrithe
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Adding a separate component to a plane diagram

Let `D` be a plane diagram with `n` components and `E` a diagram of a knot, and let `w` be a
vector of the plane such that the curve of `E` moved by `w` does not meet the curves of `D`.
Then the moved curve and the curves of `D` form a plane diagram with `n + 1` components,
`Diagram.PlaneDiagram.consKnot E w D h`: the new component has the number `0` and the component
`i` of `D` has the number `i + 1`.  Its crossings are the crossings of `E`, moved by `w`, and
the crossings of `D`, with the same signs, and the self-writhes of its components are those of
`E` and of `D`.

If `E` is the vertical projection of a knot `J` in `ℝ³` and `D` that of a link `K`, the new
diagram is the vertical projection of the link `Knot.Link.consKnot J a K h` formed by the knot
`J` moved by a vector `a` over `w` and by the components of `K`.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-- Two points of the circles with numbers `i + 1` and `j + 1` are the same exactly when the
points with numbers `i` and `j` and the same parameters are. -/
theorem sameParam_succ_iff {i j : Fin n} {s t : ℝ} :
    SameParam i.succ j.succ s t ↔ SameParam i j s t := by
  simp only [SameParam, Fin.succ_inj]

/-- Two points of the circle with number `0` among `n + 1` circles are the same exactly when
the points of a single circle with the same parameters are. -/
theorem sameParam_zero_iff {i j : Fin 1} {s t : ℝ} :
    SameParam (0 : Fin (n + 1)) 0 s t ↔ SameParam i j s t := by
  simp only [SameParam, Subsingleton.elim i j, true_and]

namespace PlaneDiagram

/-- The curve of the knot diagram `E`, moved by the vector `w`, together with the curves of the
diagram `D`, when the moved curve does not meet the curves of `D`: the new component has the
number `0` and the component `i` of `D` the number `i + 1`; the overcrossings are those of `E`
and of `D`. -/
def consKnot (E : PlaneDiagram 1) (w : EuclideanSpace ℝ (Fin 2)) (D : PlaneDiagram n)
    (h : ∀ i s t, E 0 s + w ≠ D i t) : PlaneDiagram (n + 1) where
  toFun := Fin.cons (fun t => E 0 t + w) fun i => D i
  contDiff' := by
    refine Fin.cases ?_ fun i => ?_
    · simpa only [Fin.cons_zero] using (E.contDiff 0).add contDiff_const
    · simpa only [Fin.cons_succ] using D.contDiff i
  periodic' := by
    refine Fin.cases ?_ fun i => ?_
    · intro t
      simp only [Fin.cons_zero, E.periodic 0 t]
    · simpa only [Fin.cons_succ] using D.periodic i
  deriv_ne_zero' := by
    refine Fin.cases ?_ fun i => ?_
    · intro t
      simpa only [Fin.cons_zero, deriv_add_const] using E.deriv_ne_zero 0 t
    · simpa only [Fin.cons_succ] using D.deriv_ne_zero i
  transversal' := by
    refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_
    · intro s t hst hne
      simp only [Fin.cons_zero, deriv_add_const] at hst ⊢
      exact E.transversal (add_right_cancel hst) fun hs => hne (sameParam_zero_iff.2 hs)
    · intro s t hst _
      simp only [Fin.cons_zero, Fin.cons_succ] at hst
      exact absurd hst (h j s t)
    · intro s t hst _
      simp only [Fin.cons_zero, Fin.cons_succ] at hst
      exact absurd hst.symm (h i t s)
    · intro s t hst hne
      simp only [Fin.cons_succ] at hst ⊢
      exact D.transversal hst fun hs => hne (sameParam_succ_iff.2 hs)
  no_triple' := by
    refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_ <;>
      refine Fin.cases ?_ fun k => ?_ <;> intro s t u h1 h2 <;>
      simp only [Fin.cons_zero, Fin.cons_succ] at h1 h2
    · rcases E.no_triple (i := 0) (j := 0) (k := 0) (add_right_cancel h1) (add_right_cancel h2)
        with h3 | h3 | h3
      · exact Or.inl (sameParam_zero_iff.2 h3)
      · exact Or.inr (Or.inl (sameParam_zero_iff.2 h3))
      · exact Or.inr (Or.inr (sameParam_zero_iff.2 h3))
    · exact absurd h2 (h k t u)
    · exact absurd h1 (h j s t)
    · exact absurd h1 (h j s t)
    · exact absurd h1.symm (h i t s)
    · exact absurd h1.symm (h i t s)
    · exact absurd h2.symm (h j u t)
    · rcases D.no_triple h1 h2 with h3 | h3 | h3
      · exact Or.inl (sameParam_succ_iff.2 h3)
      · exact Or.inr (Or.inl (sameParam_succ_iff.2 h3))
      · exact Or.inr (Or.inr (sameParam_succ_iff.2 h3))
  IsOver := Fin.cons (E.IsOver 0) fun i => D.IsOver i
  isOver_periodic' := by
    refine Fin.cases ?_ fun i => ?_
    · intro t
      simpa only [Fin.cons_zero] using E.isOver_periodic 0 t
    · intro t
      simpa only [Fin.cons_succ] using D.isOver_periodic i t
  isOver_crossing' := by
    refine Fin.cases ?_ fun i => ?_
    · intro s ho
      simp only [Fin.cons_zero] at ho
      obtain ⟨j, t, hst, hne⟩ := E.isOver_crossing ho
      obtain rfl := Subsingleton.elim 0 j
      exact ⟨0, t, by simp only [Fin.cons_zero, hst], fun hs => hne (sameParam_zero_iff.1 hs)⟩
    · intro s ho
      simp only [Fin.cons_succ] at ho
      obtain ⟨j, t, hst, hne⟩ := D.isOver_crossing ho
      exact ⟨j.succ, t, by simp only [Fin.cons_succ, hst],
        fun hs => hne (sameParam_succ_iff.1 hs)⟩
  isOver_xor' := by
    refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_
    · intro s t hst hne
      simp only [Fin.cons_zero] at hst ⊢
      exact E.isOver_xor (add_right_cancel hst) fun hs => hne (sameParam_zero_iff.2 hs)
    · intro s t hst _
      simp only [Fin.cons_zero, Fin.cons_succ] at hst
      exact absurd hst (h j s t)
    · intro s t hst _
      simp only [Fin.cons_zero, Fin.cons_succ] at hst
      exact absurd hst.symm (h i t s)
    · intro s t hst hne
      simp only [Fin.cons_succ] at hst ⊢
      exact D.isOver_xor hst fun hs => hne (sameParam_succ_iff.2 hs)

section ConsKnot

variable (E : PlaneDiagram 1) (w : EuclideanSpace ℝ (Fin 2)) (D : PlaneDiagram n)
  (h : ∀ i s t, E 0 s + w ≠ D i t)

/-- The new component is the curve of the knot diagram, moved. -/
theorem consKnot_zero : E.consKnot w D h 0 = fun t => E 0 t + w := rfl

/-- The other components are the curves of the given diagram. -/
theorem consKnot_succ (i : Fin n) : E.consKnot w D h i.succ = D i := by
  show Fin.cons (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 2)) (fun t => E 0 t + w)
    (fun i => D i) i.succ = D i
  rw [Fin.cons_succ]

/-- The overcrossings of the new component are those of the knot diagram. -/
theorem consKnot_isOver_zero (t : ℝ) : (E.consKnot w D h).IsOver 0 t ↔ E.IsOver 0 t := Iff.rfl

/-- The overcrossings of the other components are those of the given diagram. -/
theorem consKnot_isOver_succ (i : Fin n) (t : ℝ) :
    (E.consKnot w D h).IsOver i.succ t ↔ D.IsOver i t := by
  show (Fin.cons (α := fun _ => ℝ → Prop) (E.IsOver 0) (fun i => D.IsOver i) i.succ) t ↔ _
  rw [Fin.cons_succ]

end ConsKnot

/-! ### A diagram drawn inside another -/

section Inside

variable {n' : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram n'} {ι : Fin n → Fin n'}
  {w : EuclideanSpace ℝ (Fin 2)}

/-- If the curves of `D`, moved by `w`, are curves of `D'`, the crossings of `D`, moved by `w`,
are crossings of `D'`. -/
theorem add_mem_crossings_of_inside (hι : Function.Injective ι)
    (hD : ∀ i t, D' (ι i) t = D i t + w) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D.crossings) :
    p + w ∈ D'.crossings := by
  obtain ⟨i, j, s, t, h1, h2, hne⟩ := hp
  exact ⟨ι i, ι j, s, t, by rw [hD, h1], by rw [hD, h2], fun hs => hne ⟨hι hs.1, hs.2⟩⟩

/-- If the curves of `D`, moved by `w`, are curves of `D'` with the same overcrossings, a
crossing of `D` has the same sign as the crossing of `D'` to which it is moved. -/
theorem localWrithe_add_of_inside (hι : Function.Injective ι)
    (hD : ∀ i t, D' (ι i) t = D i t + w) (ho : ∀ i t, D'.IsOver (ι i) t ↔ D.IsOver i t)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D.crossings) :
    D'.localWrithe (p + w) = D.localWrithe p := by
  obtain ⟨i, j, s, t, rfl, h2, hne, hov, -⟩ := D.exists_over_of_mem_crossings hp
  have h' : D' (ι i) s = D' (ι j) t := by rw [hD, hD, h2]
  have hne' : ¬ SameParam (ι i) (ι j) s t := fun hs => hne ⟨hι hs.1, hs.2⟩
  have e : ∀ i s, deriv (D' (ι i)) s = deriv (D i) s := fun i s => by
    rw [show D' (ι i) = fun t => D i t + w from funext (hD i), deriv_add_const]
  rw [← hD i s, D'.localWrithe_of_over h' hne' ((ho i s).2 hov),
    D.localWrithe_of_over h2.symm hne hov, e, e]

/-- If the curves of `D`, moved by `w`, are curves of `D'` with the same overcrossings, the
components of `D` have the same self-writhes in `D'`. -/
theorem selfWrithe_of_inside (hι : Function.Injective ι) (hD : ∀ i t, D' (ι i) t = D i t + w)
    (ho : ∀ i t, D'.IsOver (ι i) t ↔ D.IsOver i t) (i : Fin n) :
    D'.selfWrithe (ι i) = D.selfWrithe i := by
  have hset : {p | ∃ s t, D' (ι i) s = p ∧ D' (ι i) t = p ∧ ¬ SameParam (ι i) (ι i) s t} =
      (· + w) '' {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t} := by
    ext p
    constructor
    · rintro ⟨s, t, h1, h2, hne⟩
      refine ⟨D i s, ⟨s, t, rfl, add_right_cancel (b := w) ?_, fun hs => hne ⟨rfl, hs.2⟩⟩, ?_⟩
      · rw [← hD, ← hD, h2, h1]
      · exact (hD i s).symm.trans h1
    · rintro ⟨q, ⟨s, t, h1, h2, hne⟩, rfl⟩
      exact ⟨s, t, by rw [hD, h1], by rw [hD, h2], fun hs => hne ⟨rfl, hs.2⟩⟩
  unfold selfWrithe
  rw [hset, finsum_mem_image (add_left_injective w).injOn]
  refine finsum_mem_congr rfl fun p hp => ?_
  obtain ⟨s, t, h1, h2, hne⟩ := hp
  exact localWrithe_add_of_inside hι hD ho ⟨i, i, s, t, h1, h2, hne⟩

end Inside

section ConsKnotCrossings

variable (E : PlaneDiagram 1) (w : EuclideanSpace ℝ (Fin 2)) (D : PlaneDiagram n)
  (h : ∀ i s t, E 0 s + w ≠ D i t)

/-- The crossings of the diagram with the new component are the crossings of the knot diagram,
moved, and the crossings of the given diagram. -/
theorem crossings_consKnot :
    (E.consKnot w D h).crossings = (· + w) '' E.crossings ∪ D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i <;>
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j <;>
      simp only [consKnot_zero, consKnot_succ] at h1 h2
    · exact Or.inl ⟨E 0 s, ⟨0, 0, s, t, rfl, add_right_cancel (h2.trans h1.symm),
        fun hs => hne (sameParam_zero_iff.2 hs)⟩, h1⟩
    · exact absurd (h1.trans h2.symm) (h j s t)
    · exact absurd (h2.trans h1.symm) (h i t s)
    · exact Or.inr ⟨i, j, s, t, h1, h2, fun hs => hne (sameParam_succ_iff.2 hs)⟩
  · rintro (⟨q, hq, rfl⟩ | hp)
    · refine add_mem_crossings_of_inside (ι := fun _ : Fin 1 => (0 : Fin (n + 1)))
        (Function.injective_of_subsingleton _) (fun i t => ?_) hq
      rw [Subsingleton.elim i 0, consKnot_zero]
    · have := add_mem_crossings_of_inside (D' := E.consKnot w D h) (w := 0)
        (Fin.succ_injective n) (fun i t => by rw [consKnot_succ, add_zero]) hp
      rwa [add_zero] at this

/-- A crossing of the knot diagram keeps its sign when the diagram is moved and put beside the
given diagram. -/
theorem localWrithe_consKnot_add {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ E.crossings) :
    (E.consKnot w D h).localWrithe (p + w) = E.localWrithe p :=
  localWrithe_add_of_inside (ι := fun _ : Fin 1 => (0 : Fin (n + 1)))
    (Function.injective_of_subsingleton _)
    (fun i t => by rw [Subsingleton.elim i 0, consKnot_zero])
    (fun i t => by rw [Subsingleton.elim i 0, consKnot_isOver_zero]) hp

/-- A crossing of the given diagram keeps its sign when the new component is added. -/
theorem localWrithe_consKnot {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D.crossings) :
    (E.consKnot w D h).localWrithe p = D.localWrithe p := by
  have := localWrithe_add_of_inside (D' := E.consKnot w D h) (w := 0) (Fin.succ_injective n)
    (fun i t => by rw [consKnot_succ, add_zero]) (fun i t => consKnot_isOver_succ E w D h i t) hp
  rwa [add_zero] at this

/-- The new component has the self-writhe of the knot diagram. -/
theorem selfWrithe_consKnot_zero : (E.consKnot w D h).selfWrithe 0 = E.selfWrithe 0 :=
  selfWrithe_of_inside (ι := fun _ : Fin 1 => (0 : Fin (n + 1)))
    (Function.injective_of_subsingleton _)
    (fun i t => by rw [Subsingleton.elim i 0, consKnot_zero])
    (fun i t => by rw [Subsingleton.elim i 0, consKnot_isOver_zero]) 0

/-- The components of the given diagram keep their self-writhes when the new component is
added. -/
theorem selfWrithe_consKnot_succ (i : Fin n) :
    (E.consKnot w D h).selfWrithe i.succ = D.selfWrithe i :=
  selfWrithe_of_inside (w := 0) (Fin.succ_injective n)
    (fun i t => by rw [consKnot_succ, add_zero]) (fun i t => consKnot_isOver_succ E w D h i t) i

end ConsKnotCrossings

end PlaneDiagram

end Diagram

namespace Knot

namespace Link

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The knot `J`, moved by the vector `a`, together with the components of the link `K`, when
the moved knot does not meet them: the new component has the number `0` and the component `i` of
`K` the number `i + 1`. -/
def consKnot (J : Link 𝓘(ℝ, F) F 1) (a : F) (K : Link 𝓘(ℝ, F) F n)
    (h : ∀ i s t, J 0 s + a ≠ K i t) : Link 𝓘(ℝ, F) F (n + 1) :=
  ofContDiff (Fin.cons (fun t => J 0 t + a) fun i => K i)
    (by
      refine Fin.cases ?_ fun i => ?_
      · simpa only [Fin.cons_zero] using (J.contDiff 0).add contDiff_const
      · simpa only [Fin.cons_succ] using K.contDiff i)
    (by
      refine Fin.cases ?_ fun i => ?_
      · intro t
        simp only [Fin.cons_zero, J.periodic 0 t]
      · simpa only [Fin.cons_succ] using K.periodic i)
    (by
      refine Fin.cases ?_ fun i => ?_
      · intro t
        simpa only [Fin.cons_zero, deriv_add_const] using J.deriv_ne_zero 0 t
      · simpa only [Fin.cons_succ] using K.deriv_ne_zero i)
    (by
      refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_ <;> intro s t hst <;>
        simp only [Fin.cons_zero, Fin.cons_succ] at hst
      · exact ⟨rfl, (J.injective (add_right_cancel hst)).2⟩
      · exact absurd hst (h j s t)
      · exact absurd hst.symm (h i t s)
      · exact ⟨congrArg Fin.succ (K.injective hst).1, (K.injective hst).2⟩)

variable (J : Link 𝓘(ℝ, F) F 1) (a : F) (K : Link 𝓘(ℝ, F) F n) (h : ∀ i s t, J 0 s + a ≠ K i t)

/-- The new component is the knot, moved. -/
theorem consKnot_zero : J.consKnot a K h 0 = fun t => J 0 t + a := rfl

/-- The other components are the components of the given link. -/
theorem consKnot_succ (i : Fin n) : J.consKnot a K h i.succ = K i := by
  show Fin.cons (α := fun _ => ℝ → F) (fun t => J 0 t + a) (fun i => K i) i.succ = K i
  rw [Fin.cons_succ]

/-- Without the new component the link is the given link. -/
theorem sublink_consKnot : (J.consKnot a K h).sublink (Fin.succEmb n) = K :=
  Link.ext fun i t => congrFun (consKnot_succ J a K h i) t

end Link

end Knot

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The vertical projection is additive. -/
theorem vertProj_add (p q : EuclideanSpace ℝ (Fin 3)) :
    vertProj (p + q) = vertProj p + vertProj q := by
  ext i
  fin_cases i <;> simp [vertProj]

/-- If the knot diagram `E` is the vertical projection of the knot `J` and the diagram `D` that
of the link `K`, the diagram formed by `E`, moved by the projection of a vector `a`, and by `D`
is the vertical projection of the link formed by `J`, moved by `a`, and by `K`. -/
theorem IsProjectionOf.consKnot {E : PlaneDiagram 1}
    {J : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hE : E.IsProjectionOf J) {D : PlaneDiagram n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K) (a : EuclideanSpace ℝ (Fin 3))
    (h2 : ∀ i s t, E 0 s + vertProj a ≠ D i t) (h3 : ∀ i s t, J 0 s + a ≠ K i t) :
    (E.consKnot (vertProj a) D h2).IsProjectionOf (J.consKnot a K h3) := by
  refine ⟨?_, ?_⟩
  · refine Fin.cases (fun t => ?_) fun i t => ?_
    · show E 0 t + vertProj a = vertProj (J 0 t + a)
      rw [vertProj_add, hE.1]
    · rw [consKnot_succ, Knot.Link.consKnot_succ, hD.1]
  · refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_ <;> intro s t hst hne
    · simp only [consKnot_zero, Knot.Link.consKnot_zero] at hst ⊢
      rw [consKnot_isOver_zero, hE.2 0 0 s t (add_right_cancel hst)
        fun hs => hne (sameParam_zero_iff.2 hs)]
      simp
    · simp only [consKnot_zero, consKnot_succ] at hst
      exact absurd hst (h2 j s t)
    · simp only [consKnot_zero, consKnot_succ] at hst
      exact absurd hst.symm (h2 i t s)
    · simp only [consKnot_succ, Knot.Link.consKnot_succ] at hst ⊢
      rw [consKnot_isOver_succ, hD.2 i j s t hst fun hs => hne (sameParam_succ_iff.2 hs)]

end PlaneDiagram

end Diagram
