/-
Tests for isotopies and moves of marked diagrams.
-/
import Canon.Diagram.MarkedMoves
import Canon.Diagram.MarkedSymmetry.Sanity
import Canon.Diagram.PlaneMoves.Sanity
import Canon.Lemmas.Diagram.MarkedBridge
import Canon.Lemmas.Diagram.MarkedCyclic
import Canon.Lemmas.Diagram.MarkedMoveFrame
import Canon.Lemmas.Diagram.MarkedOverCount
import Canon.Lemmas.Diagram.MarkedSheets
import Canon.Lemmas.Diagram.MarkedWitness
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Knot.SmoothAmbientIsotopic

/-!
# Tests for isotopies and moves of marked diagrams

* Isotopy: every diagram is isotopic to itself, to its renumberings (with the renumbering as
  correspondence of components), to the diagram with some components reversed and, in the plane,
  to its translates.  Isotopy is symmetric, carries the vertices of a component onto the vertices
  of the corresponding component and keeps the Tait numbers; a round circle and a figure-eight
  curve are not exchanged, and the kinked circle is not isotopic to the same curve with an
  adjacent corner of its vertex marked.
* Upper and lower branches are read from the marks by the counterclockwise rule, tested on the
  figure-eight curve.
* The moves are symmetric, and no diagram is related to itself by a move.  A first move creates
  a double point of one component inside the disc; the round circle and the circle with a kink
  differ by a first move, which changes the Tait number by one.  On a Hausdorff surface every
  first move changes one Tait number by one and keeps the others, so the kinked circle with
  another corner marked is not a first move away.
* What the moves keep: a first and a second move keep the old vertices with their marks; the
  closed disc of a second move contains no vertex before it and only the two new ones after it; a
  second move between strands of two different components keeps all the Tait numbers, so a
  finger pushed over another component together with a new kink is not a second move; a third
  move keeps all vertices but three with their marks, and where it keeps the two branches of a
  vertex it keeps the marked corner or replaces it by the opposite one; the triangle move with
  one crossing switched is not a third move; a third move between strands of three different
  components keeps all the Tait numbers.  A third move needs three layered strands: on a
  diagram which is stacked cyclically there is none, so the flip of an alternating triangle is
  not a third move.  A move changes its strands by homotopies of closed curves on the surface,
  which pass over no further component.
* Plane diagrams give marked diagrams, with the marked corners placed by the counterclockwise
  rule; in round discs the marked corners give back the overcrossings, a chart of the other
  handedness exchanges upper and lower at all crossings of its disc, and the Reidemeister moves
  of plane diagrams give the moves of marked diagrams.  A finger pushed over or under a circle
  is a second move, the clasp is not; a strand moved across a crossing is a third move.
* The generated relation: it contains isotopies and moves, is symmetric, composes
  correspondences, relates a diagram with its renumberings, and does not keep the Tait numbers.
  It does not tell a marked corner from the opposite one: the kinked circle with the opposite
  corner of its vertex marked is two first moves away.
  It keeps every component in its connected component of the surface: two circles on two
  sheets are related to themselves only by the correspondence which keeps each in its sheet.
  In the plane it keeps, for two different components, the parity of the number of vertices at
  which the first passes over the second: two disjoint circles are related to the circle with a
  finger pushed over it, and are not related to the clasp of the two circles.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' n'' : ℕ}

/-! ### Isotopy -/

/-- On a Hausdorff smooth surface, a diagram with its components renumbered along `e` is carried
onto the diagram by the constant isotopy, the `i`-th component onto the `e i`-th. -/
theorem isotopicVia_reindex [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n')
    (e : Fin n ≃ Fin n') : (D.reindex e).IsotopicVia e D := by
  refine ⟨fun _ => false, fun _ => id, fun _ => isCircleReparam_id, ?_, fun i t => ?_⟩
  · rw [reorient_false]
    exact Knot.SmoothAmbientIsotopic.refl _
  · rw [reorient_false]
    rfl

/-- Every marked diagram on a Hausdorff smooth surface is isotopic to itself, each component
staying in place. -/
theorem IsotopicVia.refl [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n) :
    D.IsotopicVia (Equiv.refl (Fin n)) D := by
  have h := isotopicVia_reindex D (Equiv.refl (Fin n))
  rwa [reindex_refl] at h

/-- A marked diagram on a Hausdorff smooth surface is isotopic to the diagram with some of its
components reversed: the diagrams of the source have no directions. -/
theorem isotopicVia_reorient [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n)
    (ε : Fin n → Bool) : D.IsotopicVia (Equiv.refl (Fin n)) (D.reorient ε) := by
  refine ⟨ε, fun _ => id, fun _ => isCircleReparam_id, ?_, fun i t => ?_⟩
  · rw [reindex_refl, reorient_reorient]
    exact Knot.SmoothAmbientIsotopic.refl _
  · rw [reindex_refl, reorient_reorient]
    rfl

/-- Isotopic marked diagrams lie on a Hausdorff smooth surface: the isotopy is a smooth family of
diffeomorphisms of a Hausdorff smooth manifold, as in `Knot.SmoothAmbientIsotopic`. -/
theorem IsotopicVia.isManifold_and_t2Space {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') : IsManifold J ∞ F ∧ T2Space F := by
  obtain ⟨_, _, _, hiso, _⟩ := h
  exact ⟨hiso.1, hiso.2.1⟩

/-- An isotopy carries the vertices of each component onto the vertices of the corresponding
component: the `i`-th component of `D` passes twice through some point exactly if the `e i`-th
component of `D'` does. -/
theorem IsotopicVia.exists_double_iff {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') (i : Fin n) :
    (∃ s t, D i s = D i t ∧ ¬ SameParam i i s t) ↔
      ∃ s t, D' (e i) s = D' (e i) t ∧ ¬ SameParam (e i) (e i) s t := by
  obtain ⟨ε, φ, hφ, hiso, -⟩ := h
  have hflip : ∀ s, PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) s) = s := by
    intro s
    cases ε i <;> simp [PlaneDiagram.flipParam]
  have key : ∀ s t : ℝ, D' (e i) (PlaneDiagram.flipParam (ε i) s) =
      D' (e i) (PlaneDiagram.flipParam (ε i) t) ↔ D i (φ i s) = D i (φ i t) :=
    fun s t => hiso.apply_eq_iff (x := (i, s)) (y := (i, t))
  constructor
  · rintro ⟨s, t, hst, hne⟩
    obtain ⟨s', rfl⟩ := (hφ i).surjective s
    obtain ⟨t', rfl⟩ := (hφ i).surjective t
    refine ⟨PlaneDiagram.flipParam (ε i) s', PlaneDiagram.flipParam (ε i) t', (key s' t').2 hst,
      fun hsame => hne ?_⟩
    have h1 : SameParam i i s' t' := by
      obtain ⟨-, k, hk⟩ := hsame
      exact (PlaneDiagram.sameParam_flipParam ε).1 ⟨rfl, k, hk⟩
    exact (sameParam_reparam_iff hφ).2 h1
  · rintro ⟨s, t, hst, hne⟩
    refine ⟨φ i (PlaneDiagram.flipParam (ε i) s), φ i (PlaneDiagram.flipParam (ε i) t),
      (key _ _).1 (by rw [hflip, hflip]; exact hst), fun hsame => hne ?_⟩
    have h1 := (sameParam_reparam_iff hφ).1 hsame
    have h2 := (PlaneDiagram.sameParam_flipParam ε).2 h1
    rw [hflip, hflip] at h2
    obtain ⟨-, k, hk⟩ := h2
    exact ⟨rfl, k, hk⟩

/-- Example of an isotopy which moves the diagram: a marked diagram in the plane is isotopic to
its translate by a vector `v`, the diagram with the curves `t ↦ D i t + v` and the same marks,
each component staying in place. -/
theorem isotopicVia_translate
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n,
      (∀ i t, D' i t = D i t + v) ∧ (∀ i t, D'.IsAhead i t ↔ D.IsAhead i t) ∧
      D.IsotopicVia (Equiv.refl (Fin n)) D' := by
  refine ⟨D.translate v, translate_apply D v, translate_isAhead D v, fun _ => false, fun _ => id,
    fun _ => isCircleReparam_id, ?_, fun i t => ?_⟩
  · rw [reindex_refl, reorient_false]
    exact smoothAmbientIsotopic_add_const (fun x : Fin n × ℝ => D x.1 x.2) v
  · rw [reindex_refl, reorient_false]
    rfl

/-- A change of parameter of the circle conjugated by the reversal `t ↦ -t` is a change of
parameter of the circle. -/
theorem isCircleReparam_neg_conj {φ : ℝ → ℝ} (h : IsCircleReparam φ) :
    IsCircleReparam fun t => -φ (-t) := by
  refine ⟨(h.1.comp contDiff_neg).neg, fun t => ?_, fun t => ?_⟩
  · have h1 := h.2.1 (-(t + 2 * Real.pi))
    have h2 : -(t + 2 * Real.pi) + 2 * Real.pi = -t := by ring
    rw [h2] at h1
    change -φ (-(t + 2 * Real.pi)) = -φ (-t) + 2 * Real.pi
    linarith
  · have h1 : HasDerivAt φ (deriv φ (-t)) (-t) :=
      ((h.1.differentiable (by simp)) (-t)).hasDerivAt
    have h2 := (h1.comp t (hasDerivAt_neg t)).neg
    have h3 : deriv (fun t => -φ (-t)) t = -(deriv φ (-t) * -1) := h2.deriv
    rw [h3]
    have := h.2.2 (-t)
    linarith

/-- The vertices of a diagram with reversed components, in terms of the diagram: the point at the
parameter `s` of the `i`-th component of `D.reorient ε` is a vertex exactly if the point at the
corresponding parameter of the `i`-th component of `D` is one. -/
theorem reorient_crossing_iff (D : MarkedDiagram J F n) (ε : Fin n → Bool) (i : Fin n) (s : ℝ) :
    (∃ k u, D.reorient ε i s = D.reorient ε k u ∧ ¬ SameParam i k s u) ↔
      ∃ k u, D i (PlaneDiagram.flipParam (ε i) s) = D k u ∧
        ¬ SameParam i k (PlaneDiagram.flipParam (ε i) s) u := by
  have hflip : ∀ (b : Bool) (s : ℝ),
      PlaneDiagram.flipParam b (PlaneDiagram.flipParam b s) = s := by
    intro b s
    cases b <;> simp [PlaneDiagram.flipParam]
  constructor
  · rintro ⟨k, u, h, hne⟩
    exact ⟨k, PlaneDiagram.flipParam (ε k) u, h,
      fun h' => hne ((PlaneDiagram.sameParam_flipParam ε).1 h')⟩
  · rintro ⟨k, u, h, hne⟩
    refine ⟨k, PlaneDiagram.flipParam (ε k) u, ?_, fun h' => hne ?_⟩
    · change D i (PlaneDiagram.flipParam (ε i) s) =
        D k (PlaneDiagram.flipParam (ε k) (PlaneDiagram.flipParam (ε k) u))
      rw [hflip]
      exact h
    · have h2 := (PlaneDiagram.sameParam_flipParam ε).2 h'
      rwa [hflip] at h2

/-- The vertices of a renumbered diagram, in terms of the diagram. -/
theorem reindex_crossing_iff (D : MarkedDiagram J F n') (σ : Fin n ≃ Fin n') (i : Fin n)
    (s : ℝ) :
    (∃ k u, D.reindex σ i s = D.reindex σ k u ∧ ¬ SameParam i k s u) ↔
      ∃ k u, D (σ i) s = D k u ∧ ¬ SameParam (σ i) k s u := by
  constructor
  · rintro ⟨k, u, h, hne⟩
    exact ⟨σ k, u, h, fun h' => hne ⟨σ.injective h'.1, h'.2⟩⟩
  · rintro ⟨k, u, h, hne⟩
    refine ⟨σ.symm k, u, ?_, fun h' => hne ⟨?_, h'.2⟩⟩
    · change D (σ i) s = D (σ (σ.symm k)) u
      rw [Equiv.apply_symm_apply]
      exact h
    · rw [h'.1, Equiv.apply_symm_apply]

/-- A diffeomorphism of the surface and changes of parameter carry vertices to vertices: if the
curves of `X` are the images of the reparametrised curves of `D` under the end of an isotopy,
then the point at the parameter `s` of the `i`-th component of `X` is a vertex exactly if the
point at the parameter `φ i s` of the `i`-th component of `D` is one. -/
theorem crossing_iff_of_isotopy {D X : MarkedDiagram J F n} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i))
    (hiso : Knot.SmoothAmbientIsotopic J (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2))
      (fun x : Fin n × ℝ => X x.1 x.2)) (i : Fin n) (s : ℝ) :
    (∃ k u, X i s = X k u ∧ ¬ SameParam i k s u) ↔
      ∃ k u, D i (φ i s) = D k u ∧ ¬ SameParam i k (φ i s) u := by
  have key : ∀ (k : Fin n) (u : ℝ), X i s = X k u ↔ D i (φ i s) = D k (φ k u) :=
    fun k u => hiso.apply_eq_iff (x := (i, s)) (y := (k, u))
  constructor
  · rintro ⟨k, u, h, hne⟩
    exact ⟨k, φ k u, (key k u).1 h, fun h' => hne ((sameParam_reparam_iff hφ).1 h')⟩
  · rintro ⟨k, u, h, hne⟩
    obtain ⟨u', rfl⟩ := (hφ k).surjective u
    exact ⟨k, u', (key k u').2 h, fun h' => hne ((sameParam_reparam_iff hφ).2 h')⟩

/-- Isotopy is symmetric: the inverse isotopy carries the second diagram onto the first, with
the inverse correspondence of components. -/
theorem IsotopicVia.symm {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') : D'.IsotopicVia e.symm D := by
  obtain ⟨ε, φ, hφ, hiso, hmarks⟩ := h
  have hι : ∀ i s, φ i (Function.invFun (φ i) s) = s := fun i s => (hφ i).apply_invFun s
  have hφ' : ∀ j : Fin n', IsCircleReparam fun t =>
      PlaneDiagram.flipParam (ε (e.symm j)) (Function.invFun (φ (e.symm j))
        (PlaneDiagram.flipParam (ε (e.symm j)) t)) := by
    intro j
    have hinv := (hφ (e.symm j)).invFun
    cases ε (e.symm j)
    · exact hinv
    · exact isCircleReparam_neg_conj hinv
  refine ⟨fun j => ε (e.symm j), fun j t => PlaneDiagram.flipParam (ε (e.symm j))
    (Function.invFun (φ (e.symm j)) (PlaneDiagram.flipParam (ε (e.symm j)) t)), hφ', ?_, ?_⟩
  · have h1 := hiso.symm.comp_right (fun x : Fin n' × ℝ =>
      (e.symm x.1, Function.invFun (φ (e.symm x.1)) (PlaneDiagram.flipParam (ε (e.symm x.1)) x.2)))
    have e1 : ((fun x : Fin n × ℝ => (D'.reindex e).reorient ε x.1 x.2) ∘ fun x : Fin n' × ℝ =>
        (e.symm x.1, Function.invFun (φ (e.symm x.1))
          (PlaneDiagram.flipParam (ε (e.symm x.1)) x.2))) =
        fun x : Fin n' × ℝ => D' x.1 (PlaneDiagram.flipParam (ε (e.symm x.1))
          (Function.invFun (φ (e.symm x.1)) (PlaneDiagram.flipParam (ε (e.symm x.1)) x.2))) := by
      funext x
      change D' (e (e.symm x.1)) _ = _
      rw [Equiv.apply_symm_apply]
    have e2 : ((fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) ∘ fun x : Fin n' × ℝ =>
        (e.symm x.1, Function.invFun (φ (e.symm x.1))
          (PlaneDiagram.flipParam (ε (e.symm x.1)) x.2))) =
        fun x : Fin n' × ℝ => (D.reindex e.symm).reorient (fun j => ε (e.symm j)) x.1 x.2 := by
      funext x
      change D (e.symm x.1) (φ (e.symm x.1) _) = D (e.symm x.1) _
      rw [hι]
    rw [e1, e2] at h1
    exact h1
  · have aux : ∀ {P Q A B c : Prop}, (P ∧ (B ↔ c) ↔ A) → (P ↔ Q) → (B → P) →
        (Q ∧ (A ↔ c) ↔ B) := by
      intro P Q A B c hm hPQ hB
      tauto
    have key : ∀ (i : Fin n) (t : ℝ),
        ((D.reindex e.symm).reorient fun j => ε (e.symm j)).IsAhead (e i) t ↔
          D'.IsAhead (e i) (PlaneDiagram.flipParam (ε (e.symm (e i)))
            (Function.invFun (φ (e.symm (e i)))
              (PlaneDiagram.flipParam (ε (e.symm (e i))) t))) := by
      intro i t
      have hm := hmarks i (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))
      rw [hι] at hm
      have hP := (reorient_crossing_iff (D'.reindex e) ε i
        (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))).symm.trans
        (crossing_iff_of_isotopy hφ hiso i
          (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t)))
      rw [hι] at hP
      have hQ := reindex_crossing_iff D e.symm (e i) (PlaneDiagram.flipParam (ε i) t)
      have hB := fun hb => (D'.reindex e).isAhead_crossing (i := i)
        (s := PlaneDiagram.flipParam (ε i)
          (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))) hb
      rw [Equiv.symm_apply_apply]
      rw [Equiv.symm_apply_apply] at hQ
      change (∃ k u, (D.reindex e.symm) (e i) (PlaneDiagram.flipParam (ε (e.symm (e i))) t) =
          (D.reindex e.symm) k u ∧
          ¬ SameParam (e i) k (PlaneDiagram.flipParam (ε (e.symm (e i))) t) u) ∧
        (D.IsAhead (e.symm (e i)) (PlaneDiagram.flipParam (ε (e.symm (e i))) t) ↔
          ε (e.symm (e i)) = false) ↔ _
      rw [Equiv.symm_apply_apply]
      change (∃ k u, (D'.reindex e) i (PlaneDiagram.flipParam (ε i)
          (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))) = (D'.reindex e) k u ∧
          ¬ SameParam i k (PlaneDiagram.flipParam (ε i)
            (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))) u) ∧
        (D'.IsAhead (e i) (PlaneDiagram.flipParam (ε i)
          (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))) ↔ ε i = false) ↔
          D.IsAhead i (PlaneDiagram.flipParam (ε i) t) at hm
      have hB' : D'.IsAhead (e i) (PlaneDiagram.flipParam (ε i)
          (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))) →
          ∃ k u, (D'.reindex e) i (PlaneDiagram.flipParam (ε i)
            (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))) = (D'.reindex e) k u ∧
            ¬ SameParam i k (PlaneDiagram.flipParam (ε i)
              (Function.invFun (φ i) (PlaneDiagram.flipParam (ε i) t))) u := hB
      exact aux hm (hP.trans hQ.symm) hB'
    intro j t
    have := key (e.symm j) t
    rwa [Equiv.apply_symm_apply] at this

/-- Isotopy is transitive: two isotopies one after the other carry the first diagram onto the
third, with the composed correspondence of components; a component is reversed exactly if one
of the two isotopies reverses it. -/
theorem IsotopicVia.trans {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {D'' : MarkedDiagram J F n''} {e : Fin n ≃ Fin n'} {e' : Fin n' ≃ Fin n''}
    (h : D.IsotopicVia e D') (h' : D'.IsotopicVia e' D'') : D.IsotopicVia (e.trans e') D'' := by
  obtain ⟨ε, φ, hφ, hiso, hmarks⟩ := h
  obtain ⟨ε', φ', hφ', hiso', hmarks'⟩ := h'
  have hflip : ∀ (b : Bool) (s : ℝ),
      PlaneDiagram.flipParam b (PlaneDiagram.flipParam b s) = s := by
    intro b s
    cases b <;> simp [PlaneDiagram.flipParam]
  have hxor : ∀ (a b : Bool) (s : ℝ), PlaneDiagram.flipParam (xor a b) s =
      PlaneDiagram.flipParam b (PlaneDiagram.flipParam a s) := by
    intro a b s
    cases a <;> cases b <;> simp [PlaneDiagram.flipParam]
  have hconj : ∀ i, IsCircleReparam fun t =>
      PlaneDiagram.flipParam (ε i) (φ' (e i) (PlaneDiagram.flipParam (ε i) t)) := by
    intro i
    cases ε i
    · exact hφ' (e i)
    · exact isCircleReparam_neg_conj (hφ' (e i))
  refine ⟨fun i => xor (ε i) (ε' (e i)),
    fun i t => φ i (PlaneDiagram.flipParam (ε i) (φ' (e i) (PlaneDiagram.flipParam (ε i) t))),
    fun i => (hφ i).comp (hconj i), ?_, fun i t => ?_⟩
  · have h1 := hiso.comp_right (fun x : Fin n × ℝ =>
      (x.1, PlaneDiagram.flipParam (ε x.1) (φ' (e x.1) (PlaneDiagram.flipParam (ε x.1) x.2))))
    have h2 := hiso'.comp_right (fun x : Fin n × ℝ => (e x.1, PlaneDiagram.flipParam (ε x.1) x.2))
    have e1 : ((fun x : Fin n × ℝ => (D'.reindex e).reorient ε x.1 x.2) ∘ fun x : Fin n × ℝ =>
        (x.1, PlaneDiagram.flipParam (ε x.1) (φ' (e x.1) (PlaneDiagram.flipParam (ε x.1) x.2)))) =
        (fun x : Fin n' × ℝ => D' x.1 (φ' x.1 x.2)) ∘ fun x : Fin n × ℝ =>
          (e x.1, PlaneDiagram.flipParam (ε x.1) x.2) := by
      funext x
      change D' (e x.1) (PlaneDiagram.flipParam (ε x.1) (PlaneDiagram.flipParam (ε x.1) _)) = _
      rw [hflip]
      rfl
    have e2 : ((fun x : Fin n' × ℝ => (D''.reindex e').reorient ε' x.1 x.2) ∘ fun x : Fin n × ℝ =>
        (e x.1, PlaneDiagram.flipParam (ε x.1) x.2)) =
        fun x : Fin n × ℝ =>
          (D''.reindex (e.trans e')).reorient (fun i => xor (ε i) (ε' (e i))) x.1 x.2 := by
      funext x
      change D'' (e' (e x.1)) (PlaneDiagram.flipParam (ε' (e x.1))
        (PlaneDiagram.flipParam (ε x.1) x.2)) =
        D'' (e' (e x.1)) (PlaneDiagram.flipParam (xor (ε x.1) (ε' (e x.1))) x.2)
      rw [hxor]
    rw [e1] at h1
    rw [e2] at h2
    exact h1.trans h2
  · have aux : ∀ {C' C'' A A' A'' : Prop} (b b' : Bool), (C' ∧ (A' ↔ b = false) ↔ A) →
        (C'' ∧ (A'' ↔ b' = false) ↔ A') → (C'' ↔ C') → (A' → C') → (A'' → C'') →
        (C'' ∧ (A'' ↔ xor b b' = false) ↔ A) := by
      intro C' C'' A A' A'' b b' h1 h2 h3 h4 h5
      cases b <;> cases b' <;> simp at h1 h2 ⊢ <;> tauto
    set u : ℝ := PlaneDiagram.flipParam (ε i) t with hu
    set x : ℝ := φ' (e i) u with hx
    set w : ℝ := PlaneDiagram.flipParam (ε' (e i)) u with hw
    have hm : (∃ k v, D' (e i) x = D' k v ∧ ¬ SameParam (e i) k x v) ∧
        (D'.IsAhead (e i) x ↔ ε i = false) ↔
          D.IsAhead i (φ i (PlaneDiagram.flipParam (ε i) x)) := by
      have h0 := hmarks i (PlaneDiagram.flipParam (ε i) x)
      have h1 : ((D'.reindex e).reorient ε).IsAhead i (PlaneDiagram.flipParam (ε i) x) ↔
          (∃ k v, (D'.reindex e) i x = (D'.reindex e) k v ∧ ¬ SameParam i k x v) ∧
            (D'.IsAhead (e i) x ↔ ε i = false) := by
        change (∃ k v, (D'.reindex e) i (PlaneDiagram.flipParam (ε i)
            (PlaneDiagram.flipParam (ε i) x)) = (D'.reindex e) k v ∧
          ¬ SameParam i k (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) x)) v) ∧
          (D'.IsAhead (e i) (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) x)) ↔
            ε i = false) ↔ _
        rw [hflip]
      rw [← h0, h1, reindex_crossing_iff D' e i x]
    have hm' : (∃ k v, D'' (e' (e i)) w = D'' k v ∧ ¬ SameParam (e' (e i)) k w v) ∧
        (D''.IsAhead (e' (e i)) w ↔ ε' (e i) = false) ↔ D'.IsAhead (e i) x := by
      have h0 := hmarks' (e i) u
      have h1 : ((D''.reindex e').reorient ε').IsAhead (e i) u ↔
          (∃ k v, (D''.reindex e') (e i) w = (D''.reindex e') k v ∧ ¬ SameParam (e i) k w v) ∧
            (D''.IsAhead (e' (e i)) w ↔ ε' (e i) = false) := Iff.rfl
      rw [← h0, h1, reindex_crossing_iff D'' e' (e i) w]
    have hc : (∃ k v, D'' (e' (e i)) w = D'' k v ∧ ¬ SameParam (e' (e i)) k w v) ↔
        ∃ k v, D' (e i) x = D' k v ∧ ¬ SameParam (e i) k x v := by
      rw [← reindex_crossing_iff D'' e' (e i) w]
      exact (reorient_crossing_iff (D''.reindex e') ε' (e i) u).symm.trans
        (crossing_iff_of_isotopy hφ' hiso' (e i) u)
    have hgoal : ((D''.reindex (e.trans e')).reorient fun i => xor (ε i) (ε' (e i))).IsAhead i t ↔
        (∃ k v, D'' (e' (e i)) w = D'' k v ∧ ¬ SameParam (e' (e i)) k w v) ∧
          (D''.IsAhead (e' (e i)) w ↔ xor (ε i) (ε' (e i)) = false) := by
      have h1 : ((D''.reindex (e.trans e')).reorient fun i => xor (ε i) (ε' (e i))).IsAhead i t ↔
          (∃ k v, (D''.reindex (e.trans e')) i (PlaneDiagram.flipParam (xor (ε i) (ε' (e i))) t) =
              (D''.reindex (e.trans e')) k v ∧
            ¬ SameParam i k (PlaneDiagram.flipParam (xor (ε i) (ε' (e i))) t) v) ∧
          (D''.IsAhead (e' (e i)) (PlaneDiagram.flipParam (xor (ε i) (ε' (e i))) t) ↔
            xor (ε i) (ε' (e i)) = false) := Iff.rfl
      rw [h1, hxor, ← hu, ← hw]
      exact and_congr_left fun _ => reindex_crossing_iff D'' (e.trans e') i w
    rw [hgoal]
    exact aux (ε i) (ε' (e i)) hm hm' hc (fun hb => D'.isAhead_crossing hb)
      (fun hb => D''.isAhead_crossing hb)

open Classical in
/-- Diagrams related by a diffeomorphism of the surface and changes of parameter, with
corresponding marks, have the same Tait numbers. -/
theorem tait_eq_of_isotopy {D X : MarkedDiagram J F n} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i))
    (hiso : Knot.SmoothAmbientIsotopic J (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2))
      (fun x : Fin n × ℝ => X x.1 x.2))
    (hmarks : ∀ i t, X.IsAhead i t ↔ D.IsAhead i (φ i t)) (i : Fin n) :
    X.tait i = D.tait i := by
  obtain ⟨ψ, hψ⟩ := hiso.exists_diffeomorph
  have hX : ∀ s, X i s = ψ (D i (φ i s)) := fun s => (congrFun hψ (i, s)).symm
  have hsame : ∀ s t, SameParam i i (φ i s) (φ i t) ↔ SameParam i i s t :=
    fun s t => sameParam_reparam_iff hφ
  have hsign : ∀ x, X.selfSign i (ψ x) = D.selfSign i x := by
    intro x
    unfold selfSign
    refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
    · rintro ⟨s, t, hs, ht, hne, hab⟩
      rw [hX] at hs ht
      exact ⟨φ i s, φ i t, ψ.injective hs, ψ.injective ht, fun h' => hne ((hsame s t).1 h'),
        by rw [← hmarks, ← hmarks]; exact hab⟩
    · rintro ⟨s, t, hs, ht, hne, hab⟩
      obtain ⟨s', rfl⟩ := (hφ i).surjective s
      obtain ⟨t', rfl⟩ := (hφ i).surjective t
      exact ⟨s', t', by rw [hX, hs], by rw [hX, ht], fun h' => hne ((hsame s' t').2 h'),
        by rw [hmarks, hmarks]; exact hab⟩
    · rintro ⟨s, t, hs, ht, hne⟩
      rw [hX] at hs ht
      exact ⟨φ i s, φ i t, ψ.injective hs, ψ.injective ht, fun h' => hne ((hsame s t).1 h')⟩
    · rintro ⟨s, t, hs, ht, hne⟩
      obtain ⟨s', rfl⟩ := (hφ i).surjective s
      obtain ⟨t', rfl⟩ := (hφ i).surjective t
      exact ⟨s', t', by rw [hX, hs], by rw [hX, ht], fun h' => hne ((hsame s' t').2 h')⟩
  unfold tait
  rw [← finsum_comp_equiv ψ.toEquiv]
  exact finsum_congr hsign

/-- Isotopic marked diagrams have the same Tait numbers, component by corresponding
component. -/
theorem IsotopicVia.tait_eq {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') (i : Fin n) : D.tait i = D'.tait (e i) := by
  obtain ⟨ε, φ, hφ, hiso, hmarks⟩ := h
  rw [← tait_reindex, ← tait_reorient (D'.reindex e) ε]
  exact (tait_eq_of_isotopy hφ hiso hmarks i).symm

/-- Non-example: let the second component of a marked diagram in the plane be the round circle
`t ↦ (4 + cos t, sin t)` and the third the figure-eight curve `t ↦ (8 + sin t, sin 2t)`.  No
isotopy of the plane carries the diagram onto itself with the second component carried onto the
third: the circle has no double point, and the figure-eight curve has one. -/
theorem not_isotopicVia_swap_circle_eight
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3)
    (h1 : ∀ t, D 1 t = !₂[4 + Real.cos t, Real.sin t])
    (h2 : ∀ t, D 2 t = !₂[8 + Real.sin t, Real.sin (2 * t)]) :
    ¬ D.IsotopicVia (Equiv.swap 1 2) D := by
  intro h
  have hpi := Real.pi_pos
  have hd : ∃ s t, D ((Equiv.swap (1 : Fin 3) 2) 1) s = D ((Equiv.swap (1 : Fin 3) 2) 1) t ∧
      ¬ SameParam ((Equiv.swap (1 : Fin 3) 2) 1) ((Equiv.swap (1 : Fin 3) 2) 1) s t := by
    rw [Equiv.swap_apply_left]
    refine ⟨0, Real.pi, ?_, ?_⟩
    · rw [h2, h2]
      simp
    · rintro ⟨-, k, hk⟩
      have h3 : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = 0 := by
        push_cast
        linarith
      have h4 : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
        rcases mul_eq_zero.1 h3 with h5 | h5
        · exact h5
        · exact (hpi.ne' h5).elim
      have h6 : 2 * k + 1 = 0 := by exact_mod_cast h4
      omega
  obtain ⟨s, t, hst, hne⟩ := (h.exists_double_iff 1).2 hd
  refine hne ⟨rfl, ?_⟩
  rw [h1, h1] at hst
  have hc : 4 + Real.cos s = 4 + Real.cos t := by
    have := congrFun (congrArg WithLp.ofLp hst) 0
    simpa using this
  have hs : Real.sin s = Real.sin t := by
    have := congrFun (congrArg WithLp.ofLp hst) 1
    simpa using this
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) hs

/-! ### The moves -/

/-- Reading upper and lower branches from the marks, on the figure-eight curve in the identity
chart of the plane: let the only component of a marked diagram be `t ↦ (sin t, sin 2t)`, which
passes through its vertex at the parameter `0` with velocity `(1, 2)` and at the parameter `π`
with velocity `(-1, 2)`.  The branch through `0` passes over the branch through `π` exactly if
the marked corner is bounded by the two half-branches ahead or by the two half-branches behind:
these are the upper and the lower corner, swept when turning counterclockwise from the first
branch. -/
theorem overIn_eight
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.sin (2 * t)]) :
    D.OverIn (OpenPartialHomeomorph.refl _) 0 0 0 Real.pi ↔
      (D.IsAhead 0 0 ↔ D.IsAhead 0 Real.pi) := by
  have hfun : (fun u => (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) (D 0 u)) =
      eightCurve := funext hD
  have hdet : planeDet (D.markedDir (OpenPartialHomeomorph.refl _) 0 0)
      (D.markedDir (OpenPartialHomeomorph.refl _) 0 Real.pi) =
      D.aheadSign 0 0 * D.aheadSign 0 Real.pi * 4 := by
    unfold markedDir
    rw [hfun, planeDet_smul_smul, planeDet_deriv_eightCurve_zero_pi]
  unfold OverIn
  rw [hdet]
  unfold aheadSign
  by_cases h0 : D.IsAhead 0 0 <;> by_cases h1 : D.IsAhead 0 Real.pi <;> simp [h0, h1]

/-- The first move is symmetric. -/
theorem IsMove1.symm {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') : D'.IsMove1 D := Or.symm h

/-- The second move is symmetric. -/
theorem IsMove2.symm {D D' : MarkedDiagram J F n} (h : D.IsMove2 D') : D'.IsMove2 D := Or.symm h

/-- Opposite orders are opposite both ways round: if `u`, `v` and `u'`, `v'` come in opposite
orders, then so do `u'`, `v'` and `u`, `v`. -/
theorem OppositeOrder.symm {u v u' v' : ℝ} (h : OppositeOrder u v u' v') :
    OppositeOrder u' v' u v :=
  (Or.symm h).imp And.symm And.symm

/-- Exchanging the two parameters in both pairs keeps the orders opposite. -/
theorem oppositeOrder_swap_iff {u v u' v' : ℝ} :
    OppositeOrder u v u' v' ↔ OppositeOrder v u v' u' :=
  ⟨Or.symm, Or.symm⟩

/-- Two parameters do not come in the order opposite to their own. -/
theorem not_oppositeOrder_self (u v : ℝ) : ¬ OppositeOrder u v u v := by
  rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact lt_asymm h h'

/-- Explicit values: `0` before `1` is opposite to `3` after `2`, and not to `2` before `3`. -/
theorem oppositeOrder_values : OppositeOrder 0 1 3 2 ∧ ¬ OppositeOrder 0 1 2 3 := by
  refine ⟨Or.inl ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;> norm_num at h

/-- The third move is symmetric. -/
theorem IsMove3.symm {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') : D'.IsMove3 D := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hout, hD, hD', h1, h2, h3⟩ :=
    h
  refine ⟨e, i, j, k, a, b, a', b', a'', b'', x', y', z', x, y, z, he, fun l u hi hj hk => ?_, hD',
    hD, h1.symm, h2.symm, h3.symm⟩
  obtain ⟨e1, e2⟩ := hout l u hi hj hk
  exact ⟨e1.symm, e2.symm⟩

/-- No marked diagram is related to itself by a first move: the move creates a double point. -/
theorem not_isMove1_self (D : MarkedDiagram J F n) : ¬ D.IsMove1 D := by
  have key : ∀ e i a b s t, ¬ D.AddsKink D e i a b s t := by
    rintro e i a b s t ⟨-, -, -, -, h0, h1⟩
    rw [h0] at h1
    exact ((Set.insert_nonempty _ _).ne_empty h1.symm).elim
  rintro (⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩) <;> exact key _ _ _ _ _ _ h

/-- No marked diagram is related to itself by a second move: the move creates two vertices. -/
theorem not_isMove2_self (D : MarkedDiagram J F n) : ¬ D.IsMove2 D := by
  have key : ∀ e i j a b a' b' p q, ¬ D.AddsBigon D e i j a b a' b' p q := by
    rintro e i j a b a' b' p q ⟨-, -, -, -, -, -, h0, -, -, h1, -⟩
    rw [h0] at h1
    exact ((Set.insert_nonempty _ _).ne_empty h1.symm).elim
  rintro (⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩) <;>
    exact key _ _ _ _ _ _ _ _ _ h

/-- No marked diagram is related to itself by a third move: the move reverses the order in
which the top arc meets the other two. -/
theorem not_isMove3_self (D : MarkedDiagram J F n) : ¬ D.IsMove3 D := by
  rintro ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, -, hD, hD', h1, -, -⟩
  have hx : x = x' := by
    have h := hD.2.2.2.2.1.symm.trans hD'.2.2.2.2.1
    exact Set.singleton_eq_singleton_iff.1 h
  have hy : y = y' := by
    have h := hD.2.2.2.2.2.1.symm.trans hD'.2.2.2.2.2.1
    exact Set.singleton_eq_singleton_iff.1 h
  subst hx hy
  exact not_oppositeOrder_self _ _ h1

/-- A first move creates a double point of one component inside the disc: the parameters `s`,
`t` of the new vertex are different points of the `i`-th circle with the same image, which lies
in the disc, and the arc had no double point before. -/
theorem AddsKink.vertex {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) :
    D' i s = D' i t ∧ ¬ SameParam i i s t ∧ D' i s ∈ disc e ∧
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≠ v → D i u ≠ D i v := by
  obtain ⟨-, -, -, hdisc, h0, h1⟩ := h
  have hmem : (s, t) ∈ D'.arcSelfMeet i a b := by
    rw [h1]
    exact Set.mem_insert _ _
  obtain ⟨hs, ht, hst, heq⟩ := hmem
  have hnone : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≠ v → D i u ≠ D i v := by
    intro u hu v hv huv huv'
    have : (u, v) ∈ D.arcSelfMeet i a b := ⟨hu, hv, huv, huv'⟩
    rw [h0] at this
    exact this
  have hpi := Real.pi_pos
  have hab : b < a + 2 * Real.pi := by
    by_contra hcon
    push Not at hcon
    exact hnone a ⟨le_refl a, by linarith⟩ (a + 2 * Real.pi) ⟨by linarith, hcon⟩ (by linarith)
      (D.periodic i a).symm
  refine ⟨heq, ?_, (hdisc i s).2 ⟨rfl, 0, by simpa using hs⟩, hnone⟩
  rintro ⟨-, k, hk⟩
  have h1 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
    rw [← hk]
    linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← hk]
    linarith [hs.1, hs.2, ht.1, ht.2]
  have h3 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h1 (by positivity)
  have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (by positivity)
  have h5 : -1 < k := by exact_mod_cast h3
  have h6 : k < 1 := by exact_mod_cast h4
  have h7 : k = 0 := by omega
  rw [h7] at hk
  exact hst (by simpa [sub_eq_zero] using hk)

/-! ### A first move: the round circle and the circle with a kink -/

open Classical in
/-- The Tait number of a component with exactly one vertex of its own, passed at the parameters
`s₀` and `t₀`: it is `1` if the marks at `s₀` and `t₀` are both ahead or both behind, and `-1`
otherwise. -/
theorem tait_of_one_vertex (D : MarkedDiagram J F n) (i : Fin n) (s₀ t₀ : ℝ)
    (h0 : D i s₀ = D i t₀) (hne : ¬ SameParam i i s₀ t₀)
    (hall : ∀ s t, D i s = D i t → ¬ SameParam i i s t →
      SameParam i i s s₀ ∧ SameParam i i t t₀ ∨ SameParam i i s t₀ ∧ SameParam i i t s₀) :
    D.tait i = if (D.IsAhead i s₀ ↔ D.IsAhead i t₀) then 1 else -1 := by
  have hval : ∀ s u, SameParam i i s u → D i s = D i u ∧ (D.IsAhead i s ↔ D.IsAhead i u) := by
    rintro s u ⟨-, k, hk⟩
    have e : s = u + k * (2 * Real.pi) := by linarith
    rw [e]
    exact ⟨(D.periodic i).int_mul k u, isAhead_add_int_mul D i u k⟩
  have key : ∀ s t, D i s = D i t → ¬ SameParam i i s t →
      D i s = D i s₀ ∧
        ((D.IsAhead i s ↔ D.IsAhead i t) ↔ (D.IsAhead i s₀ ↔ D.IsAhead i t₀)) := by
    intro s t h hst
    rcases hall s t h hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(hval _ _ h1).1, by rw [(hval _ _ h1).2, (hval _ _ h2).2]⟩
    · refine ⟨(hval _ _ h1).1.trans h0.symm, ?_⟩
      rw [(hval _ _ h1).2, (hval _ _ h2).2]
      exact iff_comm
  have hsign : ∀ x, D.selfSign i x =
      if x = D i s₀ then (if (D.IsAhead i s₀ ↔ D.IsAhead i t₀) then 1 else -1) else 0 := by
    intro x
    unfold selfSign
    by_cases hx : x = D i s₀
    · subst hx
      by_cases hab : (D.IsAhead i s₀ ↔ D.IsAhead i t₀)
      · rw [if_pos, if_pos rfl, if_pos hab]
        exact ⟨s₀, t₀, rfl, h0.symm, hne, hab⟩
      · rw [if_neg, if_pos, if_pos rfl, if_neg hab]
        · exact ⟨s₀, t₀, rfl, h0.symm, hne⟩
        · rintro ⟨s, t, hs, ht, hst, h⟩
          exact hab ((key s t (hs.trans ht.symm) hst).2.1 h)
    · rw [if_neg, if_neg, if_neg hx]
      · rintro ⟨s, t, hs, ht, hst⟩
        exact hx (hs.symm.trans (key s t (hs.trans ht.symm) hst).1)
      · rintro ⟨s, t, hs, ht, hst, -⟩
        exact hx (hs.symm.trans (key s t (hs.trans ht.symm) hst).1)
  unfold tait
  rw [finsum_eq_single _ (D i s₀)]
  · rw [hsign, if_pos rfl]
  · intro x hx
    rw [hsign, if_neg hx]

/-- The round circle with a kink added at the top: the marked diagram `markedKink m₁ m₂` is the
marked round circle with a kink added inside the round disc with centre `(99 / 100, 0)` and
radius `197 / 100`, on the arc of the parameters between `-arccos (-24 / 25)` and
`arccos (-24 / 25)`; the new vertex is passed at the parameters `π / 6` and `5π / 6`. -/
theorem addsKink_markedRound_markedKink (m₁ m₂ : Bool) :
    markedRound.AddsKink (markedKink m₁ m₂)
      (discChart Witness.kinkCentre (197 / 100) (by norm_num)) 0 (-Witness.kinkArc)
      Witness.kinkArc (Real.pi / 6) (5 * Real.pi / 6) := by
  have hdisc : disc (discChart Witness.kinkCentre (197 / 100) (by norm_num)) =
      Metric.closedBall Witness.kinkCentre (197 / 100) := discChart_symm_image _ (by norm_num)
  refine ⟨discChart_smooth _ _ _, fun j u hu => markedKink_off_arc m₁ m₂ j u hu, fun j u => ?_,
    fun j u => ?_, markedRound_arc_pairs, markedKink_arc_pairs m₁ m₂⟩
  · rw [hdisc]
    exact markedRound_mem_closedBall_iff j u
  · rw [hdisc]
    exact markedKink_mem_closedBall_iff m₁ m₂ j u

/-- The Tait number of the round circle with a kink at the top: `1` if the two marks at the
vertex agree and `-1` if they differ. -/
theorem tait_markedKink (m₁ m₂ : Bool) :
    (markedKink m₁ m₂).tait 0 = if m₁ = m₂ then 1 else -1 := by
  rw [tait_of_one_vertex _ 0 (Real.pi / 6) (5 * Real.pi / 6)
    ((Witness.kinkDiagram_pi_div_six false false false 0).trans
      (Witness.kinkDiagram_five_pi_div_six false false false 0).symm) not_sameParam_kink
    (fun s t h hst => markedKink_double m₁ m₂ h hst), (markedKink_isAhead m₁ m₂).1,
    (markedKink_isAhead m₁ m₂).2]
  cases m₁ <;> cases m₂ <;> simp

/-- Example of a first move, with each of the four corners of the new vertex marked.  There are
marked diagrams `D` and `D'` in the plane and a chart `e` such that: `D` is the round circle
`t ↦ (cos t, sin t)`; the curve of `D'` passes through the point `(0, 1 / 2)` at the parameters
`π / 6` and `5π / 6`, and the marked corner there is bounded by the half-branch ahead of `π / 6`
exactly if `m₁` is true and by the half-branch ahead of `5π / 6` exactly if `m₂` is true; the
closed disc of `e` is the round disc with centre `(99 / 100, 0)` and radius `197 / 100`; `D'` is
`D` with a kink added inside this disc, on the arc of the parameters between
`-arccos (-24 / 25)` and `arccos (-24 / 25)`, the new vertex being passed at `π / 6` and
`5π / 6`.  So `D` and `D'` differ by a first move, in both directions.  The move changes the
Tait number from `0` to `1` if the two marks agree and to `-1` if they differ. -/
theorem exists_isMove1_circle (m₁ m₂ : Bool) :
    ∃ (D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      D.IsMove1 D' ∧ D'.IsMove1 D ∧ D.tait 0 = 0 ∧ (D'.tait 0 = if m₁ = m₂ then 1 else -1) ∧
      D' 0 (Real.pi / 6) = !₂[0, 1 / 2] ∧ D' 0 (5 * Real.pi / 6) = !₂[0, 1 / 2] ∧
      (D'.IsAhead 0 (Real.pi / 6) ↔ m₁ = true) ∧
      (D'.IsAhead 0 (5 * Real.pi / 6) ↔ m₂ = true) ∧
      disc e = Metric.closedBall !₂[99 / 100, 0] (197 / 100) ∧
      D.AddsKink D' e 0 (-Real.arccos (-24 / 25)) (Real.arccos (-24 / 25)) (Real.pi / 6)
        (5 * Real.pi / 6) := by
  have hk := addsKink_markedRound_markedKink m₁ m₂
  refine ⟨markedRound, markedKink m₁ m₂, _, markedRound_apply,
    Or.inl ⟨_, _, _, _, _, _, hk⟩, Or.inr ⟨_, _, _, _, _, _, hk⟩, ?_, tait_markedKink m₁ m₂,
    Witness.kinkDiagram_pi_div_six false false false 0,
    Witness.kinkDiagram_five_pi_div_six false false false 0, (markedKink_isAhead m₁ m₂).1,
    (markedKink_isAhead m₁ m₂).2, discChart_symm_image _ (by norm_num), hk⟩
  refine tait_eq_zero _ 0 fun s t h => ⟨rfl, ?_⟩
  rw [markedRound_apply, markedRound_apply] at h
  have hc : Real.cos s = Real.cos t := by
    have := congrFun (congrArg WithLp.ofLp h) 0
    simpa using this
  have hs : Real.sin s = Real.sin t := by
    have := congrFun (congrArg WithLp.ofLp h) 1
    simpa using this
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs

/-- Non-example of a first move: the round circle with a kink at the top, with any corner of its
vertex marked, does not differ from itself by a first move.  The disc of a first move must meet
one of the two diagrams in an arc without double point. -/
theorem not_isMove1_markedKink_self (m₁ m₂ : Bool) :
    ¬ (markedKink m₁ m₂).IsMove1 (markedKink m₁ m₂) :=
  not_isMove1_self _

/-! ### What a first move changes -/

open Classical in
/-- Adding a kink does not change the signs of the points on the components other than that of
the kink. -/
theorem AddsKink.selfSign_eq_of_ne {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) {j : Fin n} (hj : j ≠ i) (x : F) :
    D'.selfSign j x = D.selfSign j x := by
  have hc : ∀ u, D' j u = D j u := fun u => (h.2.1 j u fun hin => hj hin.1).1
  have hm : ∀ u, D'.IsAhead j u ↔ D.IsAhead j u := fun u => (h.2.1 j u fun hin => hj hin.1).2
  unfold selfSign
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
  · simp only [hc, hm]
  · simp only [hc]

open Classical in
/-- On the component of the kink, adding a kink changes the sign of one point only, the new
vertex, from `0` to `1` or to `-1`. -/
theorem AddsKink.selfSign_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ x, D'.selfSign i x = D.selfSign i x + if x = D' i s then ε else 0 := by
  obtain ⟨hst, hne, hmem, hnone⟩ := h.vertex
  obtain ⟨-, hout, hdisc, hdisc', h0, h1⟩ := h
  have houtD : ∀ u, D i u ∉ disc e → D' i u = D i u ∧ (D'.IsAhead i u ↔ D.IsAhead i u) :=
    fun u hu => hout i u fun hin =>
      hu ((hdisc i u).2 ⟨rfl, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)
  have houtD' : ∀ u, D' i u ∉ disc e → D' i u = D i u ∧ (D'.IsAhead i u ↔ D.IsAhead i u) :=
    fun u hu => hout i u fun hin =>
      hu ((hdisc' i u).2 ⟨rfl, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)
  have hD0 : ∀ x ∈ disc e, D.selfSign i x = 0 := by
    intro x hx
    refine selfSign_eq_zero D i x fun u v hu hv => ?_
    by_contra hcon
    obtain ⟨-, m, hm⟩ := (hdisc i u).1 (by rw [hu]; exact hx)
    obtain ⟨-, m', hm'⟩ := (hdisc i v).1 (by rw [hv]; exact hx)
    refine hnone _ hm _ hm' (ne_of_not_sameParam hcon rfl m m') ?_
    rw [(D.periodic i).int_mul m u, (D.periodic i).int_mul m' v, hu, hv]
  have hD'0 : ∀ x ∈ disc e, x ≠ D' i s → D'.selfSign i x = 0 := by
    intro x hx hxs
    refine selfSign_eq_zero D' i x fun u v hu hv => ?_
    by_contra hcon
    obtain ⟨-, m, hm⟩ := (hdisc' i u).1 (by rw [hu]; exact hx)
    obtain ⟨-, m', hm'⟩ := (hdisc' i v).1 (by rw [hv]; exact hx)
    have hu' : D' i (u + m * (2 * Real.pi)) = x := by rw [(D'.periodic i).int_mul m u, hu]
    have hmem' : (u + m * (2 * Real.pi), v + m' * (2 * Real.pi)) ∈ D'.arcSelfMeet i a b :=
      ⟨hm, hm', ne_of_not_sameParam hcon rfl m m', by
        rw [(D'.periodic i).int_mul m u, (D'.periodic i).int_mul m' v, hu, hv]⟩
    rw [h1] at hmem'
    rcases hmem' with h2 | h2
    · have h3 : u + m * (2 * Real.pi) = s := congrArg Prod.fst h2
      exact hxs (by rw [← hu', h3])
    · have h3 : u + m * (2 * Real.pi) = t := congrArg Prod.fst h2
      exact hxs (by rw [← hu', h3, hst])
  have hfar : ∀ x, x ∉ disc e → D'.selfSign i x = D.selfSign i x := by
    intro x hx
    unfold selfSign
    refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD' u (by rw [hu]; exact hx)
      have ev := houtD' v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv, by
        rw [← eu.2, ← ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD u (by rw [hu]; exact hx)
      have ev := houtD v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv, by
        rw [eu.2, ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD' u (by rw [hu]; exact hx)
      have ev := houtD' v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD u (by rw [hu]; exact hx)
      have ev := houtD v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv⟩
  have hε : D'.selfSign i (D' i s) = 1 ∨ D'.selfSign i (D' i s) = -1 := by
    unfold selfSign
    by_cases hc : ∃ u v, D' i u = D' i s ∧ D' i v = D' i s ∧ ¬ SameParam i i u v ∧
        (D'.IsAhead i u ↔ D'.IsAhead i v)
    · exact Or.inl (if_pos hc)
    · right
      rw [if_neg hc, if_pos ⟨s, t, rfl, hst.symm, hne⟩]
  refine ⟨D'.selfSign i (D' i s), hε, fun x => ?_⟩
  by_cases hxs : x = D' i s
  · rw [if_pos hxs, hxs, hD0 _ hmem, zero_add]
  · rw [if_neg hxs, add_zero]
    by_cases hx : x ∈ disc e
    · rw [hD'0 x hx hxs, hD0 x hx]
    · exact hfar x hx

/-- On a Hausdorff surface, adding a kink changes the Tait number of the component of the kink
by one, up or down, and keeps the Tait numbers of the other components. -/
theorem AddsKink.tait_eq [T2Space F] {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) :
    (∀ j, j ≠ i → D'.tait j = D.tait j) ∧
      (D'.tait i = D.tait i + 1 ∨ D'.tait i = D.tait i - 1) := by
  classical
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold MarkedDiagram.tait
    exact finsum_congr fun x => h.selfSign_eq_of_ne hj x
  · obtain ⟨ε, hε, hx⟩ := h.selfSign_eq
    have hsum : D'.tait i = D.tait i + ε := by
      unfold MarkedDiagram.tait
      rw [finsum_congr hx, finsum_add_distrib (finite_support_selfSign D i),
        finsum_eq_single (fun x => if x = D' i s then ε else 0) (D' i s), if_pos rfl]
      · intro x hx
        exact if_neg hx
      · refine (Set.finite_singleton (D' i s)).subset fun x hx => ?_
        by_contra hne
        exact hx (if_neg hne)
    rcases hε with rfl | rfl
    · exact Or.inl hsum
    · exact Or.inr hsum

/-- On a Hausdorff surface a first move changes the Tait number of one component by one, up or
down, and keeps the Tait numbers of all the other components.  So a kink together with any
change which alters another Tait number, or two kinks at once, is not a first move. -/
theorem IsMove1.tait [T2Space F] {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') :
    ∃ i, (∀ j, j ≠ i → D'.tait j = D.tait j) ∧
      (D'.tait i = D.tait i + 1 ∨ D'.tait i = D.tait i - 1) := by
  rcases h with ⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩
  · exact ⟨i, h.tait_eq⟩
  · refine ⟨i, fun j hj => (h.tait_eq.1 j hj).symm, ?_⟩
    rcases h.tait_eq.2 with h2 | h2
    · exact Or.inr (by rw [h2]; ring)
    · exact Or.inl (by rw [h2]; ring)

/-- Non-example of a first move: the round circle with a kink at the top, with one corner of its
vertex marked, and the same curve with any corner marked do not differ by a first move: their
Tait numbers are equal or differ by two. -/
theorem not_isMove1_markedKink_markedKink (m₁ m₂ m₁' m₂' : Bool) :
    ¬ (markedKink m₁ m₂).IsMove1 (markedKink m₁' m₂') := by
  intro h
  obtain ⟨i, -, hi⟩ := h.tait
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [tait_markedKink, tait_markedKink] at hi
  cases m₁ <;> cases m₂ <;> cases m₁' <;> cases m₂' <;> simp at hi

/-- An isotopy keeps the marked corners.  The round circle with a kink at the top whose vertex
is marked at the corner between the two half-branches ahead, and the same curve with the mark on
its second branch changed, so that an adjacent corner is marked and the crossing is switched,
are not isotopic: their Tait numbers are `1` and `-1`. -/
theorem not_isotopicVia_markedKink (e : Fin 1 ≃ Fin 1) :
    (∀ t, markedKink true false 0 t = markedKink true true 0 t) ∧
      ((markedKink true true).IsAhead 0 (5 * Real.pi / 6) ∧
        ¬ (markedKink true false).IsAhead 0 (5 * Real.pi / 6)) ∧
      ¬ (markedKink true true).IsotopicVia e (markedKink true false) := by
  refine ⟨fun _ => rfl, ⟨(markedKink_isAhead true true).2.2 rfl, fun h => ?_⟩, fun h => ?_⟩
  · exact absurd ((markedKink_isAhead true false).2.1 h) (by decide)
  · have h1 := h.tait_eq 0
    rw [Subsingleton.elim (e 0) 0, tait_markedKink, tait_markedKink] at h1
    norm_num at h1

/-- One of two diagrams which differ by a first move keeps all the vertices of the other: every
vertex of the diagram without the kink is passed at the same parameters in the other diagram, at
the same point of the surface and with the same marks.  So a first move together with a change
of the marked corner at an old vertex is not a first move. -/
theorem IsMove1.vertex_eq {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') :
    (∀ k l u w, D k u = D l w → ¬ SameParam k l u w →
        D' k u = D k u ∧ (D'.IsAhead k u ↔ D.IsAhead k u)) ∨
      ∀ k l u w, D' k u = D' l w → ¬ SameParam k l u w →
        D k u = D' k u ∧ (D.IsAhead k u ↔ D'.IsAhead k u) := by
  rcases h with ⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩
  · exact Or.inl fun k l u w hv hne => h.eq_of_vertex hv hne
  · exact Or.inr fun k l u w hv hne => h.eq_of_vertex hv hne

/-! ### Marked diagrams of plane diagrams: the second and the third move -/

/-- A plane diagram as a marked diagram: `ofPlane P` has the curves of `P`, and the half-branch
ahead of the parameter `u` of the `k`-th curve bounds the marked corner exactly if the point is
the overcrossing of a crossing, or the undercrossing of a crossing at which the lower branch
points to the left of the upper branch.  So at every crossing the marked corner is one of the
two corners swept when turning counterclockwise from the upper branch. -/
theorem ofPlane_spec (P : PlaneDiagram n) :
    (∀ i t, ofPlane P i t = P i t) ∧
      ∀ k u, (ofPlane P).IsAhead k u ↔ P.IsOver k u ∨ ∃ i s, P i s = P k u ∧
        ¬ SameParam i k s u ∧ 0 < planeDet (deriv (P i) s) (deriv (P k) u) :=
  ⟨ofPlane_apply P, ofPlane_isAhead_iff P⟩

/-- In a round disc of the plane, read through the chart `x ↦ r⁻¹ • (x - c)`, the marked
corners of the marked diagram of a plane diagram give back its overcrossings: a branch passes
over another at a crossing exactly if it is the overcrossing of the plane diagram. -/
theorem overIn_ofPlane_round (P : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      (∀ x, e x = r⁻¹ • (x - c)) ∧ IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e ∧
      disc e = Metric.closedBall c r ∧
      ∀ i j s t, P i s = P j t → ¬ SameParam i j s t →
        ((ofPlane P).OverIn e i s j t ↔ P.IsOver i s) :=
  ⟨discChart c r hr.ne', discChart_apply c r hr.ne', isDiscChart_discChart c r hr.ne',
    disc_discChart c hr, fun _ _ _ _ h hne => overIn_ofPlane_iff c hr.ne' h hne⟩

/-- A chart of either handedness reads all the crossings in its disc in the same way: for a
disc chart of the plane, either at every crossing in its disc of every plane diagram the marked
corners make a branch pass over exactly if it is the overcrossing, or at every such crossing
they make a branch pass over exactly if the other branch is the overcrossing.  So the second and
the third move do not depend on the handedness of the chart. -/
theorem overIn_ofPlane_of_isDiscChart
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (he : IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e) :
    (∀ (n : ℕ) (P : PlaneDiagram n) (i j : Fin n) (s t : ℝ), P i s = P j t →
        ¬ SameParam i j s t → P i s ∈ disc e →
        ((ofPlane P).OverIn e i s j t ↔ P.IsOver i s)) ∨
      ∀ (n : ℕ) (P : PlaneDiagram n) (i j : Fin n) (s t : ℝ), P i s = P j t →
        ¬ SameParam i j s t → P i s ∈ disc e →
        ((ofPlane P).OverIn e i s j t ↔ P.IsOver j t) :=
  he.overIn_ofPlane_iff_isOver

/-- Plane diagrams which differ by a first Reidemeister move give marked diagrams which differ
by a first move. -/
theorem isMove1_of_isOmega1 {P P' : PlaneDiagram n} (h : P.IsOmega1 P') :
    (ofPlane P).IsMove1 (ofPlane P') :=
  isMove1_ofPlane h

/-- Plane diagrams which differ by a second Reidemeister move give marked diagrams which differ
by a second move. -/
theorem isMove2_of_isOmega2 {P P' : PlaneDiagram n} (h : P.IsOmega2 P') :
    (ofPlane P).IsMove2 (ofPlane P') :=
  isMove2_ofPlane h

/-- Plane diagrams which differ by a third Reidemeister move give marked diagrams which differ
by a third move. -/
theorem isMove3_of_isOmega3 {P P' : PlaneDiagram n} (h : P.IsOmega3 P') :
    (ofPlane P).IsMove3 (ofPlane P') :=
  isMove3_ofPlane h

/-- The Tait number of the marked diagram of a plane knot diagram is the writhe of the plane
diagram. -/
theorem tait_ofPlane (P : PlaneDiagram 1) : (ofPlane P).tait 0 = P.writhe :=
  tait_ofPlane_knot P

/-- A second move gives the plane notion back: if the marked diagram of the plane diagram `P'`
is the marked diagram of `P` with one strand pushed over another, inside the disc of any chart,
then the two new vertices are two different crossings of `P'`, and one of the two arcs is the
overcrossing of `P'` at both of them. -/
theorem AddsBigon.isOver_of_plane {P P' : PlaneDiagram n}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon (ofPlane P) (ofPlane P') e i j a b a' b' p q) :
    P' i p.1 = P' j p.2 ∧ P' i q.1 = P' j q.2 ∧ P' i p.1 ≠ P' i q.1 ∧
      ¬ SameParam i j p.1 p.2 ∧ ¬ SameParam i j q.1 q.2 ∧
      (P'.IsOver i p.1 ∧ P'.IsOver i q.1 ∨ P'.IsOver j p.2 ∧ P'.IsOver j q.2) :=
  h.isOver_of_ofPlane

/-- Example of a second move: a finger pushed over a circle.  There are marked diagrams `D` and
`D'` with two components in the plane and a chart `e` such that: `D` consists of the disjoint
round circles `t ↦ (cos t, sin t)` and `t ↦ (8 / 3 + cos t, sin t)`; the first component of
`D'` is the same round circle, and its second component passes through the points
`(1 / 2, √3 / 2)` and `(1 / 2, -√3 / 2)` of the first at the parameters `2π / 3` and `4π / 3`;
the closed disc of `e` is the round disc with centre `(4 / 3, 0)` and radius `5 / 3`; and `D'`
is `D` with the arc of the parameters between `π / 2` and `3π / 2` of the second component
pushed over the arc of the parameters between `-π / 2` and `π / 2` of the first, the two new
vertices being passed at the pairs of parameters `(2π / 3, π / 3)` and `(4π / 3, -π / 3)`.  So
`D` and `D'` differ by a second move, in both directions. -/
theorem exists_isMove2_finger_over :
    ∃ (D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2)
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      (∀ t, D 1 t = !₂[8 / 3 + Real.cos t, Real.sin t]) ∧
      (∀ t, D' 0 t = !₂[Real.cos t, Real.sin t]) ∧
      D.IsMove2 D' ∧ D'.IsMove2 D ∧
      D' 1 (2 * Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] ∧
      D' 1 (4 * Real.pi / 3) = !₂[1 / 2, -(Real.sqrt 3 / 2)] ∧
      disc e = Metric.closedBall !₂[4 / 3, 0] (5 / 3) ∧
      D.AddsBigon D' e 1 0 (Real.pi / 2) (3 * Real.pi / 2) (-(Real.pi / 2)) (Real.pi / 2)
        (2 * Real.pi / 3, Real.pi / 3) (4 * Real.pi / 3, -(Real.pi / 3)) := by
  have hk := addsBigon_ofPlane (PlaneDiagram.addsBigon_bigonDiagram true true)
  refine ⟨ofPlane (Witness.bigonDiagram false true true),
    ofPlane (Witness.bigonDiagram true true true),
    discChart Witness.bigonCentre (5 / 3) (by norm_num),
    Witness.bigonDiagram_zero_apply false true true, fun t => ?_,
    Witness.bigonDiagram_zero_apply true true true,
    Or.inl ⟨_, _, _, _, _, _, _, _, _, hk⟩, Or.inr ⟨_, _, _, _, _, _, _, _, _, hk⟩, ?_, ?_,
    disc_discChart Witness.bigonCentre (by norm_num), hk⟩
  · change Witness.bigonDiagram false true true 1 t = _
    rw [Witness.bigonDiagram_one_apply, Witness.fingerX_false]
  · change Witness.bigonDiagram true true true 1 (2 * Real.pi / 3) = _
    rw [Witness.bigonDiagram_one_apply, Witness.fingerX_true_of_le
      (by rw [Witness.cos_two_pi_div_three]; norm_num), Witness.cos_two_pi_div_three,
      Witness.sin_two_pi_div_three]
    norm_num
  · change Witness.bigonDiagram true true true 1 (4 * Real.pi / 3) = _
    rw [Witness.bigonDiagram_one_apply, Witness.fingerX_true_of_le
      (by rw [Witness.cos_four_pi_div_three]; norm_num), Witness.cos_four_pi_div_three,
      Witness.sin_four_pi_div_three]
    norm_num

/-- Example of a second move with the other arc on top: the same two circles and the same
finger as in `exists_isMove2_finger_over`, but now the arc of the first circle is pushed over
the arc of the finger. -/
theorem exists_isMove2_finger_under :
    ∃ (D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2)
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      (∀ t, D 1 t = !₂[8 / 3 + Real.cos t, Real.sin t]) ∧
      (∀ t, D' 0 t = !₂[Real.cos t, Real.sin t]) ∧
      disc e = Metric.closedBall !₂[4 / 3, 0] (5 / 3) ∧
      D.AddsBigon D' e 0 1 (-(Real.pi / 2)) (Real.pi / 2) (Real.pi / 2) (3 * Real.pi / 2)
        (-(Real.pi / 3), 4 * Real.pi / 3) (Real.pi / 3, 2 * Real.pi / 3) ∧
      D.IsMove2 D' := by
  have hk := addsBigon_ofPlane (PlaneDiagram.addsBigon_bigonDiagram_under true true)
  refine ⟨ofPlane (Witness.bigonDiagram false true true),
    ofPlane (Witness.bigonDiagram true false false),
    discChart Witness.bigonCentre (5 / 3) (by norm_num),
    Witness.bigonDiagram_zero_apply false true true, fun t => ?_,
    Witness.bigonDiagram_zero_apply true false false,
    disc_discChart Witness.bigonCentre (by norm_num), hk,
    Or.inl ⟨_, _, _, _, _, _, _, _, _, hk⟩⟩
  change Witness.bigonDiagram false true true 1 t = _
  rw [Witness.bigonDiagram_one_apply, Witness.fingerX_false]

/-- Non-example: the clasp is not a second move.  In the plane diagram
`Witness.bigonDiagram true true false` of the circle and the finger, the finger passes over the
circle at the upper crossing (its parameter `2π / 3` is an overcrossing) and under it at the
lower crossing (the parameter `-π / 3` of the circle is an overcrossing).  Its marked diagram
does not differ by a second move from the marked diagram of the two disjoint circles, whatever
the chart, the disc and the arcs: no arc is the upper one at both vertices. -/
theorem not_isMove2_clasp_circles (o₁ o₂ : Bool) :
    (Witness.bigonDiagram true true false).IsOver 1 (2 * Real.pi / 3) ∧
      (Witness.bigonDiagram true true false).IsOver 0 (-(Real.pi / 3)) ∧
      ¬ (ofPlane (Witness.bigonDiagram false o₁ o₂)).IsMove2
        (ofPlane (Witness.bigonDiagram true true false)) :=
  ⟨(Witness.bigonDiagram_isOver_one_upper true false).2 rfl,
    (Witness.bigonDiagram_isOver_zero_lower true false).2 rfl, not_isMove2_clasp o₁ o₂⟩

/-- One of two diagrams which differ by a second move keeps all the vertices of the other: every
vertex of the diagram in which the two arcs are disjoint is passed at the same parameters in the
other diagram, at the same point of the surface and with the same marks.  So a second move
together with a change of the marked corner at an old vertex is not a second move. -/
theorem IsMove2.vertex_eq {D D' : MarkedDiagram J F n} (h : D.IsMove2 D') :
    (∀ k l u w, D k u = D l w → ¬ SameParam k l u w →
        D' k u = D k u ∧ (D'.IsAhead k u ↔ D.IsAhead k u)) ∨
      ∀ k l u w, D' k u = D' l w → ¬ SameParam k l u w →
        D k u = D' k u ∧ (D.IsAhead k u ↔ D'.IsAhead k u) := by
  rcases h with ⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩
  · exact Or.inl fun k l u w hv hne => h.eq_of_vertex hv hne
  · exact Or.inr fun k l u w hv hne => h.eq_of_vertex hv hne

/-- The closed disc of a second move contains no vertex before the move, not even on its boundary
circle, and no vertices but the two new ones after it. -/
theorem AddsBigon.vertex_of_mem_disc {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i j a b a' b' p q) {k l : Fin n} {u w : ℝ}
    (hne : ¬ SameParam k l u w) :
    (D k u = D l w → D k u ∉ disc e) ∧
      (D' k u = D' l w → D' k u ∈ disc e → D' k u = D' i p.1 ∨ D' k u = D' i q.1) := by
  obtain ⟨-, -, hd, hd', hi, hj, hij, hi', hj', hij', -⟩ := h
  have key : ∀ X : MarkedDiagram J F n,
      (∀ k u, X k u ∈ disc e ↔
        PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u) →
      X.arcSelfMeet i a b = ∅ → X.arcSelfMeet j a' b' = ∅ → X k u = X l w → X k u ∈ disc e →
      ∃ x ∈ X.arcMeet i a b j a' b', X k u = X i x.1 := by
    intro X hX h0 h1 hv hmem
    have heq (m m' : ℤ) : X k (u + m * (2 * Real.pi)) = X l (w + m' * (2 * Real.pi)) := by
      rw [(X.periodic k).int_mul m u, (X.periodic l).int_mul m' w, hv]
    rcases (hX k u).1 hmem with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;>
      rcases (hX l w).1 (hv ▸ hmem) with ⟨rfl, m', hm'⟩ | ⟨rfl, m', hm'⟩
    · exact (Set.eq_empty_iff_forall_notMem.1 h0 (_, _)
        ⟨hm, hm', ne_of_not_sameParam hne rfl m m', heq m m'⟩).elim
    · exact ⟨(_, _), ⟨hm, hm', heq m m'⟩, ((X.periodic _).int_mul m u).symm⟩
    · exact ⟨(_, _), ⟨hm', hm, (heq m m').symm⟩, hv.trans ((X.periodic _).int_mul m' w).symm⟩
    · exact (Set.eq_empty_iff_forall_notMem.1 h1 (_, _)
        ⟨hm, hm', ne_of_not_sameParam hne rfl m m', heq m m'⟩).elim
  refine ⟨fun hv hmem => ?_, fun hv hmem => ?_⟩
  · obtain ⟨x, hx, -⟩ := key D hd hi hj hv hmem
    exact hij.subset hx
  · obtain ⟨x, hx, hux⟩ := key D' hd' hi' hj' hv hmem
    rcases hij'.subset hx with rfl | rfl
    exacts [Or.inl hux, Or.inr hux]

open Classical in
/-- Pushing a strand of one component over a strand of another component changes the sign of no
point as a vertex of a component with itself: inside the disc no component meets itself, in
either diagram, and outside the disc the two diagrams agree. -/
theorem AddsBigon.selfSign_eq_of_ne {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i j a b a' b' p q) (hij : i ≠ j) (l : Fin n) (x : F) :
    D'.selfSign l x = D.selfSign l x := by
  obtain ⟨-, hout, hdisc, hdisc', h0, h0', -, h1, h1', -⟩ := h
  have houtD : ∀ u, D l u ∉ disc e → D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u) :=
    fun u hu => hout l u
      (fun hin => hu ((hdisc l u).2
        (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
      (fun hin => hu ((hdisc l u).2
        (Or.inr ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
  have houtD' : ∀ u, D' l u ∉ disc e → D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u) :=
    fun u hu => hout l u
      (fun hin => hu ((hdisc' l u).2
        (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
      (fun hin => hu ((hdisc' l u).2
        (Or.inr ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
  have hzero : ∀ X : MarkedDiagram J F n,
      (∀ k u, X k u ∈ disc e ↔
        PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u) →
      X.arcSelfMeet i a b = ∅ → X.arcSelfMeet j a' b' = ∅ →
      ∀ y ∈ disc e, X.selfSign l y = 0 := by
    intro X hX hXi hXj y hy
    refine selfSign_eq_zero X l y fun u v hu hv => ?_
    by_contra hcon
    rcases (hX l u).1 (by rw [hu]; exact hy) with ⟨hl, m, hm⟩ | ⟨hl, m, hm⟩ <;>
      rcases (hX l v).1 (by rw [hv]; exact hy) with ⟨hl', m', hm'⟩ | ⟨hl', m', hm'⟩
    · subst hl
      have hmem : (u + m * (2 * Real.pi), v + m' * (2 * Real.pi)) ∈ X.arcSelfMeet l a b :=
        ⟨hm, hm', ne_of_not_sameParam hcon rfl m m', by
          rw [(X.periodic l).int_mul m u, (X.periodic l).int_mul m' v, hu, hv]⟩
      rw [hXi] at hmem
      exact hmem
    · exact hij (hl.symm.trans hl')
    · exact hij (hl'.symm.trans hl)
    · subst hl
      have hmem : (u + m * (2 * Real.pi), v + m' * (2 * Real.pi)) ∈ X.arcSelfMeet l a' b' :=
        ⟨hm, hm', ne_of_not_sameParam hcon rfl m m', by
          rw [(X.periodic l).int_mul m u, (X.periodic l).int_mul m' v, hu, hv]⟩
      rw [hXj] at hmem
      exact hmem
  by_cases hx : x ∈ disc e
  · rw [hzero D' hdisc' h1 h1' x hx, hzero D hdisc h0 h0' x hx]
  · unfold selfSign
    refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD' u (by rw [hu]; exact hx)
      have ev := houtD' v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv, by
        rw [← eu.2, ← ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD u (by rw [hu]; exact hx)
      have ev := houtD v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv, by
        rw [eu.2, ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD' u (by rw [hu]; exact hx)
      have ev := houtD' v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD u (by rw [hu]; exact hx)
      have ev := houtD v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv⟩

/-- Pushing a strand of one component over a strand of another component keeps the Tait numbers
of all components: the two new vertices are vertices of two different components, which do not
count, and no component gets a new vertex with itself. -/
theorem AddsBigon.tait_eq_of_ne {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i j a b a' b' p q) (hij : i ≠ j) (l : Fin n) :
    D'.tait l = D.tait l := by
  unfold MarkedDiagram.tait
  exact finsum_congr fun x => h.selfSign_eq_of_ne hij l x

/-- A second move keeps the Tait numbers of all components, unless its two strands belong to one
component.  So a change which pushes a strand of one component over a strand of another and
also adds a kink to one of them, or alters the Tait number of a component in any other way, is
not a second move: the two arcs of the disc get no vertices but the two where they meet. -/
theorem IsMove2.tait_eq_or {D D' : MarkedDiagram J F n} (h : D.IsMove2 D') :
    (∀ l, D'.tait l = D.tait l) ∨
      ∃ e i a b a' b' p q,
        D.AddsBigon D' e i i a b a' b' p q ∨ D'.AddsBigon D e i i a b a' b' p q := by
  rcases h with ⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩
  · by_cases hij : i = j
    · subst hij
      exact Or.inr ⟨e, i, a, b, a', b', p, q, Or.inl h⟩
    · exact Or.inl fun l => h.tait_eq_of_ne hij l
  · by_cases hij : i = j
    · subst hij
      exact Or.inr ⟨e, i, a, b, a', b', p, q, Or.inr h⟩
    · exact Or.inl fun l => (h.tait_eq_of_ne hij l).symm

/-- Example of a third move: a strand moved across the crossing of two circles.  There are
marked diagrams `D` and `D'` with three components in the plane such that: the first two
components of both are the unit circles with centres `(0, 0)` and `(6 / 5, 0)`, parametrised
from their common point `(3 / 5, 4 / 5)`; the third component passes at the parameter `0`
through the point `(3 / 5, 3 / 5)` below this common point in `D`, and through the point
`(3 / 5, 24 / 25)` above it in `D'`; and `D` and `D'` differ by a third move, in both
directions. -/
theorem exists_isMove3_strand :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3,
      (∀ s, D 0 s = !₂[3 / 5 * Real.cos s - 4 / 5 * Real.sin s,
        4 / 5 * Real.cos s + 3 / 5 * Real.sin s]) ∧
      (∀ t, D 1 t = !₂[6 / 5 - 3 / 5 * Real.cos t - 4 / 5 * Real.sin t,
        4 / 5 * Real.cos t - 3 / 5 * Real.sin t]) ∧
      (∀ t, D' 0 t = D 0 t) ∧ (∀ t, D' 1 t = D 1 t) ∧
      D 2 0 = !₂[3 / 5, 3 / 5] ∧ D' 2 0 = !₂[3 / 5, 24 / 25] ∧
      D.IsMove3 D' ∧ D'.IsMove3 D := by
  have hk := isMove3_ofPlane PlaneDiagram.isOmega3_triDiagram
  refine ⟨ofPlane (Witness.triDiagram false (Equiv.refl _)),
    ofPlane (Witness.triDiagram true (Equiv.refl _)), Witness.triA_apply, Witness.triB_apply,
    fun _ => rfl, fun _ => rfl, ?_, ?_, hk, hk.symm⟩
  · change Witness.triC false 0 = _
    rw [Witness.triC_apply, Real.sin_zero, Real.cos_zero, Witness.triY_false_of_ge (by norm_num)]
    norm_num
  · change Witness.triC true 0 = _
    rw [Witness.triC_apply, Real.sin_zero, Real.cos_zero, Witness.triY_true_of_ge (by norm_num)]
    norm_num

/-- The disc of a third move contains the three vertices of the triangle and no other vertex, not
even on its boundary circle. -/
theorem IsTriangle.eq_of_mem_disc {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ} (h : D.IsTriangle e i j k a b a' b' a'' b'' x y z)
    {l m : Fin n} {u w : ℝ} (hv : D l u = D m w) (hne : ¬ SameParam l m u w)
    (hd : D l u ∈ disc e) : D l u = D i x.1 ∨ D l u = D i y.1 ∨ D l u = D j z.1 :=
  h.eq_of_vertex hv hne hd

/-- Apart from three vertices, a third move keeps the vertices of a diagram: there are three
points of the surface such that every vertex of `D` at another point is passed at the same
parameters in `D'`, at the same point and with the same marks.  So a third move together with a
change of the marked corner at a fourth vertex is not a third move. -/
theorem IsMove3.exists_vertex_eq {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') :
    ∃ P₁ P₂ P₃ : F, ∀ (k l : Fin n) (u w : ℝ), D k u = D l w → ¬ SameParam k l u w →
      D k u ≠ P₁ → D k u ≠ P₂ → D k u ≠ P₃ →
      D' k u = D k u ∧ (D'.IsAhead k u ↔ D.IsAhead k u) :=
  h.exists_forall_vertex

/-- A third move does not switch a crossing at which it keeps the two branches: at a vertex of
`D` near whose two parameters `u` and `w` the curves of `D'` are those of `D`, for instance the
vertex of the two strands across which the third strand is moved, the marks at `u` and at `w`
are both the same in `D'` as in `D`, or both different.  So the marked corner there is the same
or the opposite one, which stand for the same crossing, and never an adjacent one. -/
theorem IsMove3.corner {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') {k l : Fin n} {u w : ℝ}
    (hv : D k u = D l w) (hne : ¬ SameParam k l u w)
    (hku : ∀ᶠ v in nhds u, D' k v = D k v) (hlw : ∀ᶠ v in nhds w, D' l v = D l v) :
    (D'.IsAhead k u ↔ D.IsAhead k u) ↔ (D'.IsAhead l w ↔ D.IsAhead l w) :=
  h.isAhead_iff_iff_of_eventuallyEq hv hne hku hlw

open Classical in
/-- A third move keeps the Tait numbers of all components, unless two of its three strands belong
to one component: if the top, the middle and the bottom arc lie on three different components,
then inside the disc no component meets itself, before or after the move, and outside the disc
the two diagrams agree. -/
theorem IsMove3.tait_eq_or {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') :
    (∀ l, D'.tait l = D.tait l) ∨
      ∃ e i j k a b a' b' a'' b'' x y z x' y' z', (i = j ∨ i = k ∨ j = k) ∧
        D.IsTriangle e i j k a b a' b' a'' b'' x y z ∧
        D'.IsTriangle e i j k a b a' b' a'' b'' x' y' z' := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, hout, hT, hT', -⟩ := h
  by_cases hne : i = j ∨ i = k ∨ j = k
  · exact Or.inr ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hne, hT, hT'⟩
  left
  have hij : i ≠ j := fun h' => hne (Or.inl h')
  have hik : i ≠ k := fun h' => hne (Or.inr (Or.inl h'))
  have hjk : j ≠ k := fun h' => hne (Or.inr (Or.inr h'))
  intro l
  have hdisc := hT.1
  have hdisc' := hT'.1
  have houtD : ∀ u, D l u ∉ disc e → D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u) :=
    fun u hu => hout l u
      (fun hin => hu ((hdisc l u).2
        (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
      (fun hin => hu ((hdisc l u).2
        (Or.inr (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩))))
      (fun hin => hu ((hdisc l u).2
        (Or.inr (Or.inr ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩))))
  have houtD' : ∀ u, D' l u ∉ disc e → D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u) :=
    fun u hu => hout l u
      (fun hin => hu ((hdisc' l u).2
        (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
      (fun hin => hu ((hdisc' l u).2
        (Or.inr (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩))))
      (fun hin => hu ((hdisc' l u).2
        (Or.inr (Or.inr ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩))))
  have hzero : ∀ (X : MarkedDiagram J F n) (w w' w'' : ℝ × ℝ),
      X.IsTriangle e i j k a b a' b' a'' b'' w w' w'' → ∀ P ∈ disc e, X.selfSign l P = 0 := by
    intro X w w' w'' hX P hP
    obtain ⟨hXd, hXi, hXj, hXk, -⟩ := hX
    refine selfSign_eq_zero X l P fun u v hu hv => ?_
    by_contra hcon
    have key : ∀ (c : Fin n) (α β : ℝ), X.arcSelfMeet c α β = ∅ →
        PlaneDiagram.OnArc c α β l u → PlaneDiagram.OnArc c α β l v → False := by
      rintro c α β hc ⟨hl, m, hm⟩ ⟨-, m', hm'⟩
      subst hl
      have hmem : (u + m * (2 * Real.pi), v + m' * (2 * Real.pi)) ∈ X.arcSelfMeet l α β :=
        ⟨hm, hm', ne_of_not_sameParam hcon rfl m m', by
          rw [(X.periodic l).int_mul m u, (X.periodic l).int_mul m' v, hu, hv]⟩
      rw [hc] at hmem
      exact hmem
    rcases (hXd l u).1 (by rw [hu]; exact hP) with h1 | h1 | h1 <;>
      rcases (hXd l v).1 (by rw [hv]; exact hP) with h2 | h2 | h2
    · exact key i a b hXi h1 h2
    · exact hij (h1.1.symm.trans h2.1)
    · exact hik (h1.1.symm.trans h2.1)
    · exact hij (h2.1.symm.trans h1.1)
    · exact key j a' b' hXj h1 h2
    · exact hjk (h1.1.symm.trans h2.1)
    · exact hik (h2.1.symm.trans h1.1)
    · exact hjk (h2.1.symm.trans h1.1)
    · exact key k a'' b'' hXk h1 h2
  unfold MarkedDiagram.tait
  refine finsum_congr fun P => ?_
  by_cases hP : P ∈ disc e
  · rw [hzero D' x' y' z' hT' P hP, hzero D x y z hT P hP]
  · unfold selfSign
    refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD' u (by rw [hu]; exact hP)
      have ev := houtD' v (by rw [hv]; exact hP)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv, by
        rw [← eu.2, ← ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD u (by rw [hu]; exact hP)
      have ev := houtD v (by rw [hv]; exact hP)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv, by
        rw [eu.2, ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD' u (by rw [hu]; exact hP)
      have ev := houtD' v (by rw [hv]; exact hP)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD u (by rw [hu]; exact hP)
      have ev := houtD v (by rw [hv]; exact hP)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv⟩

/-- After a third move, switching a crossing at which the move keeps the two branches never
gives a third move.  Let `D` and `D'` differ by a third move, let `u` and `w` be the parameters
of a vertex of `D` near which the curves of `D'` are those of `D`, and let `D''` have the curves
of `D'`, the other mark at `u` and the same mark at `w`, so that its marked corner at the vertex
is adjacent to that of `D'`.  Then `D` and `D''` do not differ by a third move. -/
theorem IsMove3.not_isMove3_switched {D D' D'' : MarkedDiagram J F n} (h : D.IsMove3 D')
    {k l : Fin n} {u w : ℝ} (hv : D k u = D l w) (hne : ¬ SameParam k l u w)
    (hku : ∀ᶠ v in nhds u, D' k v = D k v) (hlw : ∀ᶠ v in nhds w, D' l v = D l v)
    (hc : ∀ i v, D'' i v = D' i v) (hu : D''.IsAhead k u ↔ ¬ D'.IsAhead k u)
    (hw : D''.IsAhead l w ↔ D'.IsAhead l w) : ¬ D.IsMove3 D'' :=
  h.not_isMove3_of_switched hv hne hku hlw hc hu hw

/-- Non-example of a third move: the triangle move with one crossing switched.  There are marked
diagrams `D`, `D'` and `D''` with three components in the plane such that: `D` and `D'` differ
by a third move; the first two components pass through one point at their parameters `0`, a
vertex, and they are the same curves in `D` and in `D'`, so that the move carries the third
strand across this vertex; `D''` has the curves of `D'` and its marks, except that the mark of
the first component at this vertex is the other one, so that the marked corner is an adjacent
one and the crossing is switched; and `D` and `D''` do not differ by a third move.  The first
two components are the unit circles of `exists_isMove3_strand`. -/
theorem exists_not_isMove3_switched :
    ∃ D D' D'' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3,
      D.IsMove3 D' ∧ ¬ D.IsMove3 D'' ∧ D 0 0 = D 1 0 ∧
      (∀ t, D' 0 t = D 0 t) ∧ (∀ t, D' 1 t = D 1 t) ∧ (∀ i t, D'' i t = D' i t) ∧
      (D''.IsAhead 0 0 ↔ ¬ D'.IsAhead 0 0) ∧
      (∀ i t, ¬ SameParam i 0 t 0 → (D''.IsAhead i t ↔ D'.IsAhead i t)) ∧
      (∀ s, D 0 s = !₂[3 / 5 * Real.cos s - 4 / 5 * Real.sin s,
        4 / 5 * Real.cos s + 3 / 5 * Real.sin s]) ∧
      ∀ t, D 1 t = !₂[6 / 5 - 3 / 5 * Real.cos t - 4 / 5 * Real.sin t,
        4 / 5 * Real.cos t - 3 / 5 * Real.sin t] := by
  have hk := isMove3_ofPlane PlaneDiagram.isOmega3_triDiagram
  have h01 : ¬ SameParam (0 : Fin 3) 1 0 0 := fun h => by
    have := h.1
    revert this
    decide
  have h10 : ¬ SameParam (1 : Fin 3) 0 0 0 := fun h => by
    have := h.1
    revert this
    decide
  have h00 : Witness.triA 0 = Witness.triB 0 := by
    rw [Witness.triA_apply, Witness.triB_apply, Real.cos_zero, Real.sin_zero]
    norm_num
  refine ⟨ofPlane (Witness.triDiagram false (Equiv.refl _)),
    ofPlane (Witness.triDiagram true (Equiv.refl _)),
    (ofPlane (Witness.triDiagram true (Equiv.refl _))).flipMark 0 0 ⟨1, 0, h00, h01⟩, hk, ?_,
    h00, fun _ => rfl, fun _ => rfl, flipMark_apply _ _ _ _, flipMark_isAhead_self _ _ _ _,
    fun i t h => flipMark_isAhead_of_not_sameParam _ _ _ _ h, Witness.triA_apply,
    Witness.triB_apply⟩
  exact hk.not_isMove3_of_switched (k := 0) (l := 1) (u := 0) (w := 0) h00 h01
    (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
    (flipMark_apply _ _ _ _) (flipMark_isAhead_self _ _ _ _)
    (flipMark_isAhead_of_not_sameParam _ _ _ _ h10)

/-- A third move needs three layered strands, a top strand which passes over the other two and
a middle strand which passes over the bottom one.  If a plane diagram with three components is
stacked cyclically, that is if at every crossing the curve `i` passes over exactly if the other
curve is the curve `i + 1` (the first over the second, the second over the third, the third over
the first), then its marked diagram is not related to any marked diagram by a third move.  So
the flip of an alternating triangle is not a third move. -/
theorem not_isMove3_of_cyclic {P : PlaneDiagram 3}
    (hP : ∀ (i j : Fin 3) (s t : ℝ), P i s = P j t → ¬ SameParam i j s t →
      (P.IsOver i s ↔ j = i + 1))
    (Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3) :
    ¬ (ofPlane P).IsMove3 Y :=
  not_isMove3_ofPlane_of_cyclic hP Y

/-- The same curves stacked in layers and stacked cyclically: the strand is moved across the
crossing of the two circles of `exists_isMove3_strand`, from the plane diagram `P` to `P'` and
from `Q` to `Q'`, where `Q` has the curves of `P` and `Q'` those of `P'`.  In `P` and `P'` the
curves lie in layers, the curve with the larger number passing over at every crossing, and the
marked diagrams differ by a third move.  In `Q` and `Q'` the first circle passes over the second,
the second over the strand and the strand over the first circle, so that the triangle is
alternating, and the marked diagrams do not differ by a third move, in either direction. -/
theorem exists_isMove3_layered_not_isMove3_cyclic :
    ∃ P P' Q Q' : PlaneDiagram 3,
      (ofPlane P).IsMove3 (ofPlane P') ∧ ¬ (ofPlane Q).IsMove3 (ofPlane Q') ∧
      ¬ (ofPlane Q').IsMove3 (ofPlane Q) ∧ (∀ i t, Q i t = P i t) ∧ (∀ i t, Q' i t = P' i t) ∧
      (∀ (i j : Fin 3) (s t : ℝ), P i s = P j t → ¬ SameParam i j s t →
        (P.IsOver i s ↔ j < i)) ∧
      (∀ (i j : Fin 3) (s t : ℝ), P' i s = P' j t → ¬ SameParam i j s t →
        (P'.IsOver i s ↔ j < i)) ∧
      (∀ (i j : Fin 3) (s t : ℝ), Q i s = Q j t → ¬ SameParam i j s t →
        (Q.IsOver i s ↔ j = i + 1)) ∧
      (∀ (i j : Fin 3) (s t : ℝ), Q' i s = Q' j t → ¬ SameParam i j s t →
        (Q'.IsOver i s ↔ j = i + 1)) ∧
      (∀ s, P 0 s = !₂[3 / 5 * Real.cos s - 4 / 5 * Real.sin s,
        4 / 5 * Real.cos s + 3 / 5 * Real.sin s]) ∧
      (∀ t, P 1 t = !₂[6 / 5 - 3 / 5 * Real.cos t - 4 / 5 * Real.sin t,
        4 / 5 * Real.cos t - 3 / 5 * Real.sin t]) ∧
      (∀ t, P' 0 t = P 0 t) ∧ (∀ t, P' 1 t = P 1 t) ∧
      P 2 0 = !₂[3 / 5, 3 / 5] ∧ P' 2 0 = !₂[3 / 5, 24 / 25] := by
  refine ⟨Witness.triDiagram false (Equiv.refl _), Witness.triDiagram true (Equiv.refl _),
    Witness.cycDiagram false, Witness.cycDiagram true,
    isMove3_ofPlane PlaneDiagram.isOmega3_triDiagram,
    not_isMove3_ofPlane_of_cyclic (fun i j s t h hne => Witness.cycDiagram_isOver_iff false h hne)
      _,
    not_isMove3_ofPlane_of_cyclic (fun i j s t h hne => Witness.cycDiagram_isOver_iff true h hne)
      _,
    fun _ _ => rfl, fun _ _ => rfl,
    fun i j s t h hne => Witness.triDiagram_isOver_iff_of_eq false (Equiv.refl _) h
      (Witness.triCurve_ne_of_crossing h hne),
    fun i j s t h hne => Witness.triDiagram_isOver_iff_of_eq true (Equiv.refl _) h
      (Witness.triCurve_ne_of_crossing h hne),
    fun i j s t h hne => Witness.cycDiagram_isOver_iff false h hne,
    fun i j s t h hne => Witness.cycDiagram_isOver_iff true h hne,
    Witness.triA_apply, Witness.triB_apply, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · change Witness.triC false 0 = _
    rw [Witness.triC_apply, Real.sin_zero, Real.cos_zero, Witness.triY_false_of_ge (by norm_num)]
    norm_num
  · change Witness.triC true 0 = _
    rw [Witness.triC_apply, Real.sin_zero, Real.cos_zero, Witness.triY_true_of_ge (by norm_num)]
    norm_num

/-! ### The components move by homotopies -/

open Classical in
/-- Two closed curves which agree wherever they do not both run in the disc of a chart are
homotopic: each point stays in place or moves along the segment inside the disc. -/
theorem exists_homotopy_of_disc [T2Space F]
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsDiscChart J e) {c c' : ℝ → F}
    (hc : Continuous c) (hc' : Continuous c') (hp : Function.Periodic c (2 * Real.pi))
    (hp' : Function.Periodic c' (2 * Real.pi))
    (h : ∀ u, c u ∈ disc e ∧ c' u ∈ disc e ∨ c' u = c u) :
    ∃ G : unitInterval × ℝ → F, Continuous G ∧ (∀ u, G (0, u) = c u ∧ G (1, u) = c' u) ∧
      (∀ r, Function.Periodic (fun u => G (r, u)) (2 * Real.pi)) ∧
      ∀ r u, G (r, u) = c u ∨ G (r, u) ∈ disc e := by
  have hK : IsClosed (disc e) := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono he.2.2)).isClosed
  have hs : disc e ⊆ e.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_target (he.2.2 hx)
  have hb : ∀ x ∈ disc e, e x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [e.right_inv (he.2.2 hx)]
  let A : Set (unitInterval × ℝ) := {p | c p.2 ∈ disc e ∧ c' p.2 ∈ disc e}
  let B : Set (unitInterval × ℝ) := {p | c' p.2 = c p.2}
  let f : unitInterval × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    (1 - (p.1 : ℝ)) • e (c p.2) + (p.1 : ℝ) • e (c' p.2)
  have hf : ∀ p ∈ A, f p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p hp =>
    convex_closedBall _ _ (hb _ hp.1) (hb _ hp.2) (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  let G : unitInterval × ℝ → F := fun p => if p ∈ A then e.symm (f p) else c p.2
  have hGA : ∀ p ∈ A, G p = e.symm (f p) := fun p hp => if_pos hp
  have hGB : ∀ p ∈ B, G p = c p.2 := fun p (hp : c' p.2 = c p.2) => by
    by_cases hA : p ∈ A
    · rw [hGA p hA]
      have : f p = e (c p.2) := by
        simp only [f, hp, ← add_smul, sub_add_cancel, one_smul]
      rw [this, e.left_inv (hs hA.1)]
    · exact if_neg hA
  refine ⟨G, ?_, fun u => ?_, fun r u => ?_, fun r u => ?_⟩
  · have hA : IsClosed A := (hK.preimage (hc.comp continuous_snd)).inter
      (hK.preimage (hc'.comp continuous_snd))
    have hB : IsClosed B := isClosed_eq (hc'.comp continuous_snd) (hc.comp continuous_snd)
    have hU : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p => h p.2
    rw [← continuousOn_univ, ← hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · refine ContinuousOn.congr (e.continuousOn_symm.comp (t := e.target) ?_
        fun p hp => he.2.2 (hf p hp)) hGA
      have h1 : ContinuousOn (fun p : unitInterval × ℝ => e (c p.2)) A :=
        e.continuousOn.comp (hc.comp continuous_snd).continuousOn fun p hp => hs hp.1
      have h2 : ContinuousOn (fun p : unitInterval × ℝ => e (c' p.2)) A :=
        e.continuousOn.comp (hc'.comp continuous_snd).continuousOn fun p hp => hs hp.2
      have h3 : Continuous fun p : unitInterval × ℝ => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h3).continuousOn.smul h1).add (h3.continuousOn.smul h2)
    · exact (hc.comp continuous_snd).continuousOn.congr hGB
  · rcases h u with hu | hu
    · rw [hGA (0, u) hu, hGA (1, u) hu]
      simp [f, e.left_inv (hs hu.1), e.left_inv (hs hu.2)]
    · exact ⟨hGB (0, u) hu, (hGB (1, u) hu).trans hu.symm⟩
  · simp only [G, A, f, Set.mem_ofPred_eq, hp u, hp' u]
  · by_cases hA : (r, u) ∈ A
    · exact .inr (hGA _ hA ▸ ⟨f (r, u), hf _ hA, rfl⟩)
    · exact .inl (if_neg hA)

/-- The diagram `D'` arises from `D` by homotopies of the components in `S`: the other components
stay as they are, and each point of a component in `S` stays in place or keeps off the other
components. -/
def IsHomotopicOff (D D' : MarkedDiagram J F n) (S : Set (Fin n)) : Prop :=
  (∀ j ∉ S, ∀ u, D' j u = D j u) ∧
    ∀ i ∈ S, ∃ G : unitInterval × ℝ → F, Continuous G ∧
      (∀ u, G (0, u) = D i u ∧ G (1, u) = D' i u) ∧
      (∀ r, Function.Periodic (fun u => G (r, u)) (2 * Real.pi)) ∧
      ∀ r u, G (r, u) = D i u ∨ ∀ j v, D j v = G (r, u) → j ∈ S

/-- A change inside the disc of a chart which contains points of the components in `S` only is made
by homotopies of these components. -/
theorem isHomotopicOff_of_disc {D D' : MarkedDiagram J F n} {S : Set (Fin n)}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsDiscChart J e)
    (hS : ∀ i u, D i u ∈ disc e → i ∈ S)
    (h : ∀ i u, D i u ∈ disc e ∧ D' i u ∈ disc e ∨ D' i u = D i u) : D.IsHomotopicOff D' S := by
  have : T2Space F := D.t2Space
  refine ⟨fun j hj u => (h j u).resolve_left fun hu => hj (hS j u hu.1), fun i hi => ?_⟩
  obtain ⟨G, hG, h01, hper, hin⟩ := exists_homotopy_of_disc he (D.contMDiff i).continuous
    (D'.contMDiff i).continuous (D.periodic i) (D'.periodic i) (h i)
  exact ⟨G, hG, h01, hper, fun r u => (hin r u).imp_right fun hd j v hv => hS j v (hv ▸ hd)⟩

/-- **A first move changes one component by a homotopy**, which does not pass over the other
components. -/
theorem IsMove1.exists_isHomotopicOff_singleton {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') :
    ∃ k, D.IsHomotopicOff D' {k} := by
  rcases h with ⟨e, k, a, b, s, t, he, hout, hD, hD', -⟩ | ⟨e, k, a, b, s, t, he, hout, hD, hD', -⟩
  · refine ⟨k, isHomotopicOff_of_disc he (fun i u hu => ((hD i u).1 hu).1) fun i u => ?_⟩
    by_cases hu : PlaneDiagram.InArc k a b i u
    · exact .inl ⟨(hD i u).2 hu.onArc, (hD' i u).2 hu.onArc⟩
    · exact .inr (hout i u hu).1
  · refine ⟨k, isHomotopicOff_of_disc he (fun i u hu => ((hD' i u).1 hu).1) fun i u => ?_⟩
    by_cases hu : PlaneDiagram.InArc k a b i u
    · exact .inl ⟨(hD' i u).2 hu.onArc, (hD i u).2 hu.onArc⟩
    · exact .inr (hout i u hu).1.symm

/-- **A second move changes two strands by homotopies** which do not pass over further
components. -/
theorem IsMove2.exists_isHomotopicOff_pair {D D' : MarkedDiagram J F n} (h : D.IsMove2 D') :
    ∃ k l, D.IsHomotopicOff D' {k, l} := by
  rcases h with ⟨e, k, l, a, b, a', b', p, q, he, hout, hD, hD', -⟩ |
    ⟨e, k, l, a, b, a', b', p, q, he, hout, hD, hD', -⟩
  · refine ⟨k, l, isHomotopicOff_of_disc he
      (fun i u hu => ((hD i u).1 hu).imp And.left And.left) fun i u => ?_⟩
    by_cases hu : PlaneDiagram.InArc k a b i u ∨ PlaneDiagram.InArc l a' b' i u
    · have := hu.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc
      exact .inl ⟨(hD i u).2 this, (hD' i u).2 this⟩
    · exact .inr (hout i u (fun h1 => hu (.inl h1)) fun h2 => hu (.inr h2)).1
  · refine ⟨k, l, isHomotopicOff_of_disc he
      (fun i u hu => ((hD' i u).1 hu).imp And.left And.left) fun i u => ?_⟩
    by_cases hu : PlaneDiagram.InArc k a b i u ∨ PlaneDiagram.InArc l a' b' i u
    · have := hu.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc
      exact .inl ⟨(hD' i u).2 this, (hD i u).2 this⟩
    · exact .inr (hout i u (fun h1 => hu (.inl h1)) fun h2 => hu (.inr h2)).1.symm

/-- **A third move changes three strands by homotopies** which do not pass over further
components. -/
theorem IsMove3.exists_isHomotopicOff_triple {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') :
    ∃ k l m, D.IsHomotopicOff D' {k, l, m} := by
  obtain ⟨e, k, l, m, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hout, hT, hT', -⟩ := h
  refine ⟨k, l, m, isHomotopicOff_of_disc he
    (fun i u hu => ((hT.1 i u).1 hu).imp And.left (Or.imp And.left And.left)) fun i u => ?_⟩
  by_cases hu : PlaneDiagram.InArc k a b i u ∨ PlaneDiagram.InArc l a' b' i u ∨
      PlaneDiagram.InArc m a'' b'' i u
  · have := hu.imp PlaneDiagram.InArc.onArc
      (Or.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc)
    exact .inl ⟨(hT.1 i u).2 this, (hT'.1 i u).2 this⟩
  · exact .inr (hout i u (fun h1 => hu (.inl h1)) (fun h2 => hu (.inr (.inl h2)))
      fun h3 => hu (.inr (.inr h3))).1

/-! ### The generated relation -/

/-- An isotopy is a sequence of one step, with the same correspondence of components. -/
theorem MoveEquivalentVia.of_isotopicVia {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') : D.MoveEquivalentVia e D' := by
  have h' := MoveEquivalentVia.isotopy (MoveEquivalentVia.refl (D := D)) h
  rwa [Equiv.refl_trans] at h'

/-- A first move is a sequence of one step, each component staying in place. -/
theorem MoveEquivalentVia.of_isMove1 {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') :
    D.MoveEquivalentVia (Equiv.refl (Fin n)) D' :=
  MoveEquivalentVia.move1 MoveEquivalentVia.refl h

/-- A second move is a sequence of one step, each component staying in place. -/
theorem MoveEquivalentVia.of_isMove2 {D D' : MarkedDiagram J F n} (h : D.IsMove2 D') :
    D.MoveEquivalentVia (Equiv.refl (Fin n)) D' :=
  MoveEquivalentVia.move2 MoveEquivalentVia.refl h

/-- A third move is a sequence of one step, each component staying in place. -/
theorem MoveEquivalentVia.of_isMove3 {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') :
    D.MoveEquivalentVia (Equiv.refl (Fin n)) D' :=
  MoveEquivalentVia.move3 MoveEquivalentVia.refl h

/-- Sequences can be put one after the other, and the correspondences of components are
composed. -/
theorem MoveEquivalentVia.trans {D : MarkedDiagram J F n} {X : MarkedDiagram J F n'}
    {Y : MarkedDiagram J F n''} {e : Fin n ≃ Fin n'} {e' : Fin n' ≃ Fin n''}
    (h : D.MoveEquivalentVia e X) (h' : X.MoveEquivalentVia e' Y) :
    D.MoveEquivalentVia (e.trans e') Y := by
  induction h' with
  | refl => rwa [Equiv.trans_refl]
  | isotopy _ hiso ih =>
    rw [← Equiv.trans_assoc]
    exact MoveEquivalentVia.isotopy ih hiso
  | move1 _ hm ih => exact MoveEquivalentVia.move1 ih hm
  | move2 _ hm ih => exact MoveEquivalentVia.move2 ih hm
  | move3 _ hm ih => exact MoveEquivalentVia.move3 ih hm

/-- On a Hausdorff smooth surface, a diagram with its components renumbered along `e` is related
to the diagram by the empty sequence of moves after a constant isotopy, and the correspondence of
components is `e`. -/
theorem moveEquivalentVia_reindex [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n')
    (e : Fin n ≃ Fin n') : (D.reindex e).MoveEquivalentVia e D :=
  MoveEquivalentVia.of_isotopicVia (isotopicVia_reindex D e)

/-- The generated relation is symmetric, with the inverse correspondence of components: the
sequence can be run backwards. -/
theorem MoveEquivalentVia.symm {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.MoveEquivalentVia e D') : D'.MoveEquivalentVia e.symm D := by
  induction h with
  | refl => exact MoveEquivalentVia.refl
  | isotopy _ hiso ih => exact (MoveEquivalentVia.of_isotopicVia hiso.symm).trans ih
  | move1 _ hm ih =>
    have h1 := (MoveEquivalentVia.of_isMove1 hm.symm).trans ih
    rwa [Equiv.refl_trans] at h1
  | move2 _ hm ih =>
    have h1 := (MoveEquivalentVia.of_isMove2 hm.symm).trans ih
    rwa [Equiv.refl_trans] at h1
  | move3 _ hm ih =>
    have h1 := (MoveEquivalentVia.of_isMove3 hm.symm).trans ih
    rwa [Equiv.refl_trans] at h1

/-- Example of a sequence of a move and an isotopy, and the reason for the Tait numbers in the
statement about diagrams of the same framed link: the round circle `t ↦ (cos t, sin t)` is
transformed into a circle with a kink moved by the vector `v`, whose vertex `(0, 1 / 2) + v` is
passed at the parameters `π / 6` and `5π / 6`; the first has Tait number `0` and the second
Tait number `1`.  So diagrams related by isotopies and moves need not have the same Tait
numbers. -/
theorem moveEquivalentVia_circle_kink (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      D' 0 (Real.pi / 6) = !₂[0, 1 / 2] + v ∧ D' 0 (5 * Real.pi / 6) = !₂[0, 1 / 2] + v ∧
      D.MoveEquivalentVia (Equiv.refl (Fin 1)) D' ∧ D.tait 0 = 0 ∧ D'.tait 0 = 1 := by
  obtain ⟨D, D', -, hD, hmove, -, ht, ht', h1, h2, -⟩ := exists_isMove1_circle true true
  obtain ⟨D'', hD'', -, hiso⟩ := isotopicVia_translate D' v
  refine ⟨D, D'', hD, by rw [hD'', h1], by rw [hD'', h2], ?_, ht, ?_⟩
  · have h3 := MoveEquivalentVia.isotopy (MoveEquivalentVia.of_isMove1 hmove) hiso
    rwa [Equiv.refl_trans] at h3
  · have h3 := hiso.tait_eq 0
    rw [Equiv.refl_apply] at h3
    rw [← h3, ht']
    simp

/-- The mark in the opposite corner.  Take the round circle with a kink at the top, with any
corner of its vertex marked, and the same curve with the opposite corner marked: both marks of
the vertex are changed, so the Tait number is the same.  Removing the kink by a first move and
adding it again with the other mark transforms one diagram into the other: the generated
relation does not tell a corner from the opposite one. -/
theorem moveEquivalentVia_markedKink_opposite (m₁ m₂ : Bool) :
    (∀ t, markedKink (!m₁) (!m₂) 0 t = markedKink m₁ m₂ 0 t) ∧
      ((markedKink (!m₁) (!m₂)).IsAhead 0 (Real.pi / 6) ↔
        ¬ (markedKink m₁ m₂).IsAhead 0 (Real.pi / 6)) ∧
      ((markedKink (!m₁) (!m₂)).IsAhead 0 (5 * Real.pi / 6) ↔
        ¬ (markedKink m₁ m₂).IsAhead 0 (5 * Real.pi / 6)) ∧
      (markedKink (!m₁) (!m₂)).tait 0 = (markedKink m₁ m₂).tait 0 ∧
      (markedKink m₁ m₂).MoveEquivalentVia (Equiv.refl (Fin 1)) (markedKink (!m₁) (!m₂)) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [(markedKink_isAhead (!m₁) (!m₂)).1, (markedKink_isAhead m₁ m₂).1]
    cases m₁ <;> simp
  · rw [(markedKink_isAhead (!m₁) (!m₂)).2, (markedKink_isAhead m₁ m₂).2]
    cases m₂ <;> simp
  · rw [tait_markedKink, tait_markedKink]
    cases m₁ <;> cases m₂ <;> simp
  · have h1 : (markedKink m₁ m₂).IsMove1 markedRound :=
      Or.inr ⟨_, _, _, _, _, _, addsKink_markedRound_markedKink m₁ m₂⟩
    have h2 : markedRound.IsMove1 (markedKink (!m₁) (!m₂)) :=
      Or.inl ⟨_, _, _, _, _, _, addsKink_markedRound_markedKink (!m₁) (!m₂)⟩
    exact MoveEquivalentVia.move1 (MoveEquivalentVia.of_isMove1 h1) h2

/-- Example: a marked diagram of three components in the plane with its first two components
exchanged is related to the diagram itself, the first component corresponding to the second and
the second to the first. -/
theorem moveEquivalentVia_swap
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3) :
    (D.reindex (Equiv.swap 0 1)).MoveEquivalentVia (Equiv.swap 0 1) D :=
  moveEquivalentVia_reindex D _

/-- Related diagrams have the same number of components. -/
theorem MoveEquivalentVia.card_eq {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (_ : D.MoveEquivalentVia e D') : n = n' :=
  Fin.equiv_iff_eq.1 ⟨e⟩

/-- On a Hausdorff smooth surface, a chain of steps which keep the numbering (isotopies carrying
each component onto the component with the same number, and moves) from `D` to the renumbering
of `D'` along `e` is a sequence from `D` to `D'` inducing the correspondence `e`. -/
theorem moveEquivalentVia_of_reflTransGen [IsManifold J ∞ F] [T2Space F]
    {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'}
    (h : Relation.ReflTransGen (fun X Y : MarkedDiagram J F n =>
      X.IsotopicVia (Equiv.refl (Fin n)) Y ∨ X.IsMove1 Y ∨ X.IsMove2 Y ∨ X.IsMove3 Y) D
      (D'.reindex e)) : D.MoveEquivalentVia e D' := by
  have key : ∀ Y : MarkedDiagram J F n, Relation.ReflTransGen (fun X Y : MarkedDiagram J F n =>
      X.IsotopicVia (Equiv.refl (Fin n)) Y ∨ X.IsMove1 Y ∨ X.IsMove2 Y ∨ X.IsMove3 Y) D Y →
      D.MoveEquivalentVia (Equiv.refl (Fin n)) Y := by
    intro Y hY
    induction hY with
    | refl => exact MoveEquivalentVia.refl
    | tail _ hstep ih =>
      rcases hstep with h1 | h1 | h1 | h1
      · have := MoveEquivalentVia.isotopy ih h1
        rwa [Equiv.refl_trans] at this
      · exact MoveEquivalentVia.move1 ih h1
      · exact MoveEquivalentVia.move2 ih h1
      · exact MoveEquivalentVia.move3 ih h1
  have h2 := (key _ h).trans (moveEquivalentVia_reindex D' e)
  rwa [Equiv.refl_trans] at h2

/-- Plane diagrams which are plane isotopic, for instance by a translation or a rotation of the
plane, by a change of parameter or by a renumbering of the curves, give isotopic marked diagrams;
the correspondence of components is the one given by the isotopy of the plane. -/
theorem IsotopicVia.of_planeIsotopic {P P' : PlaneDiagram n} (h : P.PlaneIsotopic P') :
    ∃ e : Fin n ≃ Fin n, (ofPlane P).IsotopicVia e (ofPlane P') :=
  exists_isotopicVia_ofPlane h

/-- Plane diagrams which an isotopy of the plane carries onto each other curve by curve, the
`i`-th curve onto the `i`-th curve, give isotopic marked diagrams, every component staying in
its place. -/
theorem IsotopicVia.of_numberedIsotopic {P P' : PlaneDiagram n} (h : P.NumberedIsotopic P') :
    (ofPlane P).IsotopicVia (Equiv.refl (Fin n)) (ofPlane P') :=
  isotopicVia_ofPlane h

/-- The relation generated by isotopies and the moves `R̄₁`, `R̄₂`, `R̄₃` contains the classical
one: plane diagrams which are related by isotopies of the plane and Reidemeister moves give
marked diagrams which are related by a sequence of isotopies and moves; the correspondence of
components is the one given by the isotopies of the plane. -/
theorem MoveEquivalentVia.of_reidemeisterEquivalent {P P' : PlaneDiagram n}
    (h : P.ReidemeisterEquivalent P') :
    ∃ e : Fin n ≃ Fin n, (ofPlane P).MoveEquivalentVia e (ofPlane P') :=
  exists_moveEquivalentVia_ofPlane h

/-- A sequence of isotopies and moves keeps every component of a diagram in its connected
component of the surface: if the sequence transforms `D` into `D'` and induces the
correspondence `e` of components, then the `e i`-th component of `D'` lies in the connected
component of the surface which contains the `i`-th component of `D`. -/
theorem MoveEquivalentVia.connectedComponent_eq {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} (h : D.MoveEquivalentVia e D') (i : Fin n)
    (s t : ℝ) : connectedComponent (D' (e i) t) = connectedComponent (D i s) :=
  h.connectedComponent_apply_eq i s t

/-- Example of a correspondence of components that no sequence induces.  On the disjoint union
of two planes take the unit circle around the origin of the first plane and the unit circle
around `(3, 0)` of the second plane.  No sequence of isotopies and moves transforms this diagram
into itself with the two circles exchanged. -/
theorem not_moveEquivalentVia_swap_twoSheets :
    (∀ t, sheetCircles ![false, true] 0 t = Sum.inl !₂[Real.cos t, Real.sin t]) ∧
      (∀ t, sheetCircles ![false, true] 1 t = Sum.inr !₂[Real.cos t + 3, Real.sin t]) ∧
      ¬ (sheetCircles ![false, true]).MoveEquivalentVia (Equiv.swap 0 1)
        (sheetCircles ![false, true]) := by
  refine ⟨fun t => ?_, fun t => ?_, fun h => ?_⟩
  · rw [sheetCircles_apply]
    simp [sheetIncl]
  · rw [sheetCircles_apply]
    simp [sheetIncl]
  · have h0 := h.sheet_eq 0
    simp at h0

/-- The diagram of two circles in two different planes is transformed into itself by isotopies
and moves only with every component staying in place: the identity is the only correspondence of
its components that a sequence induces. -/
theorem moveEquivalentVia_twoSheets_iff (e : Fin 2 ≃ Fin 2) :
    (sheetCircles ![false, true]).MoveEquivalentVia e (sheetCircles ![false, true]) ↔
      e = Equiv.refl (Fin 2) := by
  constructor
  · intro h
    have key : ∀ i, e i = i := by
      intro i
      have hi := h.sheet_eq i
      generalize e i = j at hi
      fin_cases i <;> fin_cases j <;> simp_all
    exact Equiv.ext key
  · rintro rfl
    exact MoveEquivalentVia.refl

/-- Example of two diagrams that are not related, whatever the correspondence of components: on
the disjoint union of two planes, two circles in different planes are not transformed by
isotopies and moves into two circles in the same plane. -/
theorem not_moveEquivalentVia_twoSheets_oneSheet :
    (∀ t, sheetCircles ![false, false] 0 t = Sum.inl !₂[Real.cos t, Real.sin t]) ∧
      (∀ t, sheetCircles ![false, false] 1 t = Sum.inl !₂[Real.cos t + 3, Real.sin t]) ∧
      ∀ e : Fin 2 ≃ Fin 2,
        ¬ (sheetCircles ![false, true]).MoveEquivalentVia e (sheetCircles ![false, false]) := by
  refine ⟨fun t => ?_, fun t => ?_, fun e h => ?_⟩
  · rw [sheetCircles_apply]
    simp [sheetIncl]
  · rw [sheetCircles_apply]
    simp [sheetIncl]
  · have h1 := h.sheet_eq 1
    generalize e 1 = j at h1
    fin_cases j <;> simp at h1

/-- What a sequence keeps in the plane.  Read a vertex of a marked diagram in the plane in the
plane itself, that is in the identity chart.  If a sequence of isotopies and moves transforms
`D` into `D'` and induces the correspondence `e` of components, then for two different
components `i` and `j` of `D` the number of vertices at which the `i`-th passes over the `j`-th
has the same parity as the number of vertices of `D'` at which the `e i`-th component passes
over the `e j`-th: an isotopy carries these vertices onto each other, a first and a third move
keep their number, and a second move creates or removes two of them. -/
theorem MoveEquivalentVia.ncard_over_mod_two
    {D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n'}
    {e : Fin n ≃ Fin n'} (h : D.MoveEquivalentVia e D') {i j : Fin n} (hij : i ≠ j) :
    {x | ∃ s t, D' (e i) s = x ∧ D' (e j) t = x ∧
        D'.OverIn (OpenPartialHomeomorph.refl _) (e i) s (e j) t}.ncard % 2 =
      {x | ∃ s t, D i s = x ∧ D j t = x ∧
        D.OverIn (OpenPartialHomeomorph.refl _) i s j t}.ncard % 2 :=
  h.ncard_overPoints_mod_two hij

/-- Example and non-example on one connected surface, the plane, with the same number of
components.  Let `P` be the plane diagram of two disjoint unit circles, around the origin and
around `(8 / 3, 0)`.  Let `Q` be the diagram in which a finger of the second circle is pushed
over the first, which it crosses at the points passed at the pairs of parameters
`(2π / 3, π / 3)` and `(4π / 3, -π / 3)`, the finger passing over at both crossings.  Let `R`
be the clasp: the same curves as `Q`, the finger passing over at the first crossing and the
circle at the second.  Then a sequence of moves transforms the marked diagram of `P` into that
of `Q`, and no sequence of isotopies and moves transforms it into that of `R`, whatever the
correspondence of components. -/
theorem exists_moveEquivalentVia_finger_not_clasp :
    ∃ P Q R : PlaneDiagram 2,
      (ofPlane P).MoveEquivalentVia (Equiv.refl (Fin 2)) (ofPlane Q) ∧
      (∀ e : Fin 2 ≃ Fin 2, ¬ (ofPlane P).MoveEquivalentVia e (ofPlane R)) ∧
      (∀ i t, R i t = Q i t) ∧
      Q.IsOver 1 (2 * Real.pi / 3) ∧ Q.IsOver 1 (4 * Real.pi / 3) ∧
      R.IsOver 1 (2 * Real.pi / 3) ∧ R.IsOver 0 (-(Real.pi / 3)) ∧
      Q 1 (2 * Real.pi / 3) = Q 0 (Real.pi / 3) ∧ Q 1 (4 * Real.pi / 3) = Q 0 (-(Real.pi / 3)) ∧
      (∀ t, P 0 t = !₂[Real.cos t, Real.sin t]) ∧
      ∀ t, P 1 t = !₂[8 / 3 + Real.cos t, Real.sin t] := by
  have hpi := Real.pi_pos
  have hk := addsBigon_ofPlane (PlaneDiagram.addsBigon_bigonDiagram true true)
  refine ⟨Witness.bigonDiagram false true true, Witness.bigonDiagram true true true,
    Witness.bigonDiagram true true false,
    MoveEquivalentVia.of_isMove2 (Or.inl ⟨_, _, _, _, _, _, _, _, _, hk⟩),
    fun e h => not_moveEquivalentVia_clasp true true e.symm h.symm, fun _ _ => rfl,
    (Witness.bigonDiagram_isOver_one_upper true true).2 rfl,
    (Witness.bigonDiagram_isOver_one_lower true true).2 rfl,
    (Witness.bigonDiagram_isOver_one_upper true false).2 rfl,
    (Witness.bigonDiagram_isOver_zero_lower true false).2 rfl, ?_, ?_,
    Witness.bigonDiagram_zero_apply false true true, fun t => ?_⟩
  · exact ((Witness.bigonDiagram_zero_eq_one_iff_of_mem true true true
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm
  · exact ((Witness.bigonDiagram_zero_eq_one_iff_of_mem true true true
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
  · rw [Witness.bigonDiagram_one_apply, Witness.fingerX_false]

end MarkedDiagram

end Diagram
