/-
Tests for the series of configuration space integrals of a knot.
-/
import Canon.Jacobi.KnotSeries
import Canon.Jacobi.FramingIndependence.Sanity
import Canon.Lemmas.Jacobi.ChordGaussIntegral
import Canon.Lemmas.Jacobi.ChordTwist
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.NamingOrbits
import Canon.Lemmas.Jacobi.OfClosedSpaceDegree
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Kontsevich.MorseLinks

/-!
# Tests for `Canon.Jacobi.KnotSeries`

* the class of a chord is that of the chord of the library and is not zero; a graph with a
  component off the circle has class zero; reversing a vertex changes the sign; the tripod with
  slots and legs in the same cyclic order is two chords side by side less two crossed chords, and
  a chord with a bubble is twice that;
* the classes satisfy IHX, and the class of a chord lies in degree one and in no other;
* a graph with a loop has class zero, every Jacobi diagram on the circle is the class of a named
  graph, and two chords side by side are independent of two crossed chords;
* the renamings are as many as the namings, integral times class does not depend on the naming,
  and the series is the sum over the classes of diagrams, each divided by its automorphisms;
* the series begins with `1 + I(K; θ)/2 θ`, where `I(K; θ)` is Gauss's double integral; on the
  round circle it vanishes;
* on the knots isotopic to the round circle the part of degree one takes every real multiple of
  the chord, so the series is no invariant of isotopy.
-/


noncomputable section

namespace Jacobi.KnotSeriesSanity

open scoped Manifold

open Diagram

variable (k : Type*) [Field k] [CharZero k]

/-- One chord. -/
def chord : Diagram (Fin 0) (Fin 2) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := Equiv.swap_apply_self _ _
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · fin_cases l <;> simp

/-- Value: the class of one chord is the chord of the library. -/
theorem closedClass_chord :
    chord.closedClass k = TangleSpace.of k _ SmallDiagram.strut := by
  have h : chord.IsLegLinked := fun v => v.elim0
  rw [closedClass, dif_pos h]
  refine (TangleSpace.of_iso ⟨Equiv.equivOfIsEmpty (Fin 0) Empty, Equiv.refl (Fin 2),
    Diagram.ext ?_, fun _ => ?_⟩).symm
  · rintro (⟨v, _⟩ | l)
    · exact v.elim
    · fin_cases l <;> rfl
  · exact List.IsRotated.refl _

/-- Example: the class of one chord is not zero. -/
theorem closedClass_chord_ne_zero : chord.closedClass k ≠ 0 := by
  rw [closedClass_chord]
  intro h
  refine SupportSpace.of_ne_zero_of_isEmpty (k := k) (closed := fun _ : Unit => true)
    SmallDiagram.strut.toSupport (inferInstanceAs (IsEmpty Empty)) ?_
  rw [← SupportSpace.ofClosedSpace_of]
  exact (congrArg (SupportSpace.ofClosedSpace k) h).trans (map_zero _)

/-- A theta graph off the circle. -/
def theta : Diagram (Fin 2) (Fin 0) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
    Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 1)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 2))
  pair_pair := by decide
  pair_ne := by decide

/-- Non-example: a component without univalent vertex makes no diagram on the circle. -/
theorem closedClass_theta : theta.closedClass k = 0 := by
  have h : ¬ theta.IsLegLinked := fun h => (h 0).choose.elim0
  rw [closedClass, dif_neg h]

/-- Property: reversing the orientation of a vertex changes the sign of the class. -/
theorem closedClass_reverseVertex {t s : ℕ} (D : Diagram (Fin t) (Fin s)) (v : Fin t) :
    (D.reverseVertex v).closedClass k = -D.closedClass k := by
  have hij : (1 : Fin 3) ≠ 2 := by decide
  have hinv : (D.reverseVertex v).reverseVertex v = D := by
    unfold reverseVertex
    rw [← conj_mul, Equiv.swap_mul_self, conj_one]
  by_cases h : D.IsLegLinked
  · have h' : (D.reverseVertex v).IsLegLinked := fun u =>
      (h u).imp fun _ hl => Diagram.Linked.conj_swap_slots v 1 2 hl
    rw [closedClass, dif_pos h', closedClass, dif_pos h]
    exact TangleSpace.of_swapSlots (D.toTangleDiagram h) v hij
  · have h' : ¬ (D.reverseVertex v).IsLegLinked := fun h' => h fun u => by
      obtain ⟨l, hl⟩ := h' u
      have := Diagram.Linked.conj_swap_slots v 1 2 hl
      exact ⟨l, by rwa [show (D.reverseVertex v).conj _ = D from hinv] at this⟩
    rw [closedClass, dif_neg h', closedClass, dif_neg h, neg_zero]

/-- The named tripod: slot `i` of the vertex is joined to the leg `i`. -/
def tripod : Diagram (Fin 1) (Fin 3) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 1) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 2)
  pair_pair := by decide
  pair_ne := by decide

theorem isLegLinked_tripod : tripod.IsLegLinked := fun v =>
  ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, by rw [Subsingleton.elim v 0]; rfl⟩⟩

/-- Value: the tripod whose slots follow the circle is two chords side by side less two crossed
chords, so that the cyclic order of the legs is that of their names and not the reverse one. -/
theorem closedClass_tripod :
    tripod.closedClass k =
      TangleSpace.of k _ SmallDiagram.parallelChords -
        TangleSpace.of k _ SmallDiagram.crossedChords := by
  rw [closedClass, dif_pos isLegLinked_tripod, ← TangleSpace.of_tripod_eq_sub]
  refine (TangleSpace.of_iso ⟨Equiv.ofUnique (Fin 1) Unit, Equiv.refl (Fin 3),
    Diagram.ext ?_, fun _ => ?_⟩).symm
  · rintro (⟨⟨⟩, i⟩ | l)
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · exact List.IsRotated.refl _

/-- Property: IHX. For an edge between slot `0` of two vertices the class is the sum of the two
classes in which slot `2` of one vertex has exchanged partners with slot `1`, respectively slot
`2`, of the other. -/
theorem closedClass_ihx {t s : ℕ} (D : Diagram (Fin t) (Fin s)) {v w : Fin t} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    D.closedClass k =
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).closedClass k +
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).closedClass k := by
  by_cases h : D.IsLegLinked
  · have hsw : ∀ j : Fin 3, j ≠ 0 →
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).IsLegLinked := fun j hj u =>
      (h u).imp fun _ hl => Diagram.Linked.conj_swap_ihx hD (by decide) hj hl
    rw [closedClass, dif_pos h, closedClass, dif_pos (hsw 1 (by decide)), closedClass,
      dif_pos (hsw 2 (by decide))]
    exact TangleSpace.of_ihx (D.toTangleDiagram h) hD hvw
  · have hsw : ∀ j : Fin 3, j ≠ 0 →
        ¬ (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).IsLegLinked := by
      intro j hj h'
      refine h fun u => ?_
      obtain ⟨l, hl⟩ := h' u
      have hD' : (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inl (v, 0)) =
          Sum.inl (w, 0) := by
        simp only [Diagram.conj, Diagram.map, Equiv.symm_swap]
        simp [Equiv.swap_apply_def, hD, hj.symm]
      have hl' := Diagram.Linked.conj_swap_ihx hD' (i := 2) (by decide) hj hl
      rw [← conj_mul, Equiv.swap_mul_self, conj_one] at hl'
      exact ⟨l, hl'⟩
    rw [closedClass, dif_neg h, closedClass, dif_neg (hsw 1 (by decide)), closedClass,
      dif_neg (hsw 2 (by decide)), add_zero]

/-- Value: the class of one chord, a graph with two vertices, lies in degree one and in no other
degree. -/
theorem closedClass_chord_mem_degreePart_iff (n : ℕ) :
    chord.closedClass k ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n ↔
      n = 1 := by
  refine ⟨fun hn => ?_, fun hn => chord.closedClass_mem_degreePart k (by omega)⟩
  by_contra hne
  have hstrut : SupportSpace.ofClosedSpace k (chord.closedClass k) ≠ 0 := by
    rw [closedClass_chord, SupportSpace.ofClosedSpace_of]
    exact SupportSpace.of_ne_zero_of_isEmpty (k := k) (closed := fun _ : Unit => true)
      SmallDiagram.strut.toSupport (inferInstanceAs (IsEmpty Empty))
  have h1 := SupportSpace.ofClosedSpace_mem_degreePart k
    (chord.closedClass_mem_degreePart k (n := 1) rfl)
  exact hstrut (Submodule.disjoint_def.1
    (SupportSpace.iSupIndep_degreePart.pairwiseDisjoint hne) _
    (SupportSpace.ofClosedSpace_mem_degreePart k hn) h1)

/-- Value: one chord has two namings, which its two automorphisms permute, and the tripod with
three legs in a given cyclic order has `18`. -/
theorem circleNamingCount_values : circleNamingCount 0 2 = 2 ∧ circleNamingCount 1 3 = 18 := by
  decide

/-- Value: the trivalent vertices are named in `t!` ways, each with `6` orders of its slots. -/
theorem circleNamingCount_three_one : circleNamingCount 3 1 = 1296 := by decide

/-- Property: naming one more trivalent vertex chooses its name among `t + 1` and one of the six
orders of its half-edges. -/
theorem circleNamingCount_add_vertex (t s : ℕ) :
    circleNamingCount (t + 1) s = 6 * (t + 1) * circleNamingCount t s := by
  simp only [circleNamingCount, Nat.factorial_succ, pow_succ]
  ring

/-- Property: a graph with a loop has class zero, as exchanging the two ends of the loop changes
the sign and not the graph. -/
theorem closedClass_eq_zero_of_loop {t s : ℕ} (D : Diagram (Fin t) (Fin s)) (v : Fin t)
    (hD : D.pair (Sum.inl (v, 1)) = Sum.inl (v, 2)) : D.closedClass k = 0 := by
  have h : D.reverseVertex v = D := by
    refine Diagram.ext fun x => ?_
    have h2 : D.pair (Sum.inl (v, 2)) = Sum.inl (v, 1) := by rw [← hD, D.pair_pair]
    simp only [reverseVertex, conj, map_pair, Equiv.symm_swap]
    by_cases hx1 : x = Sum.inl (v, 1)
    · subst hx1; simp [hD, h2]
    by_cases hx2 : x = Sum.inl (v, 2)
    · subst hx2; simp [hD, h2]
    rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne
      (fun e => hx2 (by rw [(D.pair_eq_iff).1 e, hD]))
      (fun e => hx1 (by rw [(D.pair_eq_iff).1 e, h2]))]
  have h' := closedClass_reverseVertex k D v
  rw [h] at h'
  exact (smul_eq_zero.1 (show (2 : k) • D.closedClass k = 0 by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h')).resolve_left two_ne_zero

/-- Example: every Jacobi diagram on the circle is the class of a named graph, so nothing of the
source's notion is left out. -/
theorem exists_closedClass_eq (E : TangleDiagram Unit) :
    ∃ (t s : ℕ) (D : Diagram (Fin t) (Fin s)), D.closedClass k = TangleSpace.of k _ E := by
  classical
  let f : E.V ≃ Fin (Fintype.card E.V) := Fintype.equivFin _
  let g : Fin (E.legs ()).length ≃ E.L := (E.legs_nodup ()).getEquivOfForallMemList _ fun l => by
    obtain ⟨⟨⟩, h⟩ := E.legs_cover l
    exact h
  refine ⟨_, _, E.graph.map (TangleDiagram.halfEdgeEquiv f g.symm), ?_⟩
  have h : (E.graph.map (TangleDiagram.halfEdgeEquiv f g.symm)).IsLegLinked :=
    Invariance.isLegLinked_rename f g.symm E.linked_leg
  rw [closedClass, dif_pos h]
  refine TangleSpace.of_iso ⟨f, g.symm, rfl, fun u => ?_⟩
  refine SiteKind.SameLegs.of_eq _ ?_
  show List.finRange _ = (E.legs u).map g.symm
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_finRange, eq_comm, Equiv.symm_apply_eq]
  rfl

/-- Two chords that join the legs exchanged by `σ`. -/
def twoChords (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    Diagram (Fin 0) (Fin 4) where
  pair := Equiv.sumCongr (Equiv.refl _) σ
  pair_pair := by rintro (⟨v, _⟩ | l) <;> simp [h]
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · simpa using h' l

/-- Value: the named chord diagrams of degree two are those of the library. -/
theorem closedClass_twoChords (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l)
    (h' : ∀ l, σ l ≠ l) : (twoChords σ h h').closedClass k =
      TangleSpace.of k _ (SmallDiagram.chords σ h h') := by
  have hl : (twoChords σ h h').IsLegLinked := fun v => v.elim0
  rw [closedClass, dif_pos hl]
  refine (TangleSpace.of_iso ⟨Equiv.equivOfIsEmpty (Fin 0) Empty, Equiv.refl (Fin 4),
    Diagram.ext ?_, fun _ => ?_⟩).symm
  · rintro (⟨v, _⟩ | l)
    · exact v.elim
    · rfl
  · exact List.IsRotated.refl _

/-- Value: in degree two the classes of two chords side by side and of two crossed chords are
independent, so the space there has dimension at least two. -/
theorem closedClass_parallel_crossed_independent :
    LinearIndependent k ![
      (twoChords (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)).closedClass k,
      (twoChords (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)).closedClass k] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [closedClass_twoChords, closedClass_twoChords] at hab
  have h2 : a • FramingIndependenceTest.cls k SmallDiagram.parallelChords 2 (by decide) +
      b • FramingIndependenceTest.cls k SmallDiagram.crossedChords 2 (by decide) = 0 :=
    Subtype.ext hab
  have h3 := congrArg (ClosedSpace.FIQuotient.mk k 2) h2
  rw [map_add, map_smul, map_smul, map_zero, FramingIndependenceTest.mk_cls_eq_zero_of_hasIsolatedChord
    k _ _ FramingIndependenceTest.hasIsolatedChord_parallelChords, smul_zero, zero_add] at h3
  have hb : b = 0 :=
    (smul_eq_zero.1 h3).resolve_right (FramingIndependenceTest.mk_cls_crossedChords_ne_zero k)
  subst hb
  rw [zero_smul, add_zero] at hab
  refine ⟨(smul_eq_zero.1 hab).resolve_right fun h0 => ?_, rfl⟩
  refine SupportSpace.of_ne_zero_of_isEmpty (k := k) (closed := fun _ : Unit => true)
    SmallDiagram.parallelChords.toSupport (inferInstanceAs (IsEmpty Empty)) ?_
  rw [← SupportSpace.ofClosedSpace_of]
  exact (congrArg (SupportSpace.ofClosedSpace k) h0).trans (map_zero _)

/-- Value: the class of the chord with a bubble, the wheel with two spokes, is twice the class of
the tripod: twice two chords side by side less two crossed chords. -/
theorem closedClass_wheelGraph_two :
    (wheelGraph 2).closedClass k =
      2 • (TangleSpace.of k _ SmallDiagram.parallelChords -
        TangleSpace.of k _ SmallDiagram.crossedChords) := by
  have h : (wheelGraph 2).IsLegLinked := (wheelDiagram 2).linked_leg
  rw [closedClass, dif_pos h, ← TangleSpace.of_wheelDiagram_two]
  rfl

/-- Value: the namings are as many as the renamings: permutations of the vertices and of the
slots at each, and rotations of the legs. -/
theorem circleNamingCount_eq_card (t s : ℕ) :
    Nat.card (NamingOrbits.renamings t (NamingOrbits.rotations s)) = circleNamingCount t s :=
  NamingOrbits.card_circleRenamings t s

/-- Property: integral times class does not depend on the naming of the vertices, the slots and
the legs. -/
theorem integral_smul_class_rename {t s : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (D : Diagram (Fin t) (Fin s)) {e : Equiv.Perm (HalfEdge (Fin t) (Fin s))}
    (he : e ∈ NamingOrbits.renamings t (NamingOrbits.rotations s)) :
    (D.map e).knotConfigurationIntegral γ • (D.map e).closedClass ℝ =
      D.knotConfigurationIntegral γ • D.closedClass ℝ :=
  NamingOrbits.integral_smul_class_map γ D he

/-- Property: the integral changes sign with the orientation of a vertex. -/
theorem integral_reverseVertex {t s : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (D : Diagram (Fin t) (Fin s)) (v : Fin t) :
    (D.reverseVertex v).knotConfigurationIntegral γ = -D.knotConfigurationIntegral γ :=
  Invariance.knotConfigurationIntegral_reverseVertex D v γ

/-- Property: the source's formula.  In every degree the series is the sum, over one diagram `E`
of each isomorphism class without small loop, of `I(K; E)/#Aut E [E]`. -/
theorem component_eq_sum_classes
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    ∃ C : (s : ℕ) → Finset (Diagram (Fin (2 * n - s)) (Fin s)),
      (∀ s, ∀ D : Diagram (Fin (2 * n - s)) (Fin s), D.IsLoopFree →
        ∃! E, E ∈ C s ∧
          ∃ e ∈ NamingOrbits.renamings (2 * n - s) (NamingOrbits.rotations s), E.map e = D) ∧
      (∀ s, ∀ E ∈ C s, E.IsLoopFree) ∧
      GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
        (knotConfigurationSeries ℝ K) = ∑ s ∈ Finset.range (2 * n + 1), ∑ E ∈ C s,
        (Nat.card (NamingOrbits.automorphisms
            (NamingOrbits.renamings (2 * n - s) (NamingOrbits.rotations s)) E) : ℝ)⁻¹ •
          (E.knotConfigurationIntegral (K 0) • E.closedClass ℝ) := by
  obtain ⟨C, h₁, h₂, h₃⟩ := NamingOrbits.exists_classes_knotConfigurationTerm (K 0) n
  refine ⟨C, h₁, h₂, ?_⟩
  show PowerSeries.coeff n (PowerSeries.mk (knotConfigurationTerm ℝ (K 0))) = _
  rw [PowerSeries.coeff_mk, h₃]

variable [Algebra ℝ k]

/-- Value: the series begins with the empty diagram. -/
theorem component_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 0
      (knotConfigurationSeries k K) = 1 := by
  show PowerSeries.coeff 0 (PowerSeries.mk (knotConfigurationTerm k (K 0))) = 1
  rw [PowerSeries.coeff_mk, knotConfigurationTerm_zero]

/-- Value: the part of degree one is half the Gauss integral times the chord, the one chord having
two automorphisms. -/
theorem component_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
      (knotConfigurationSeries k K) =
        algebraMap ℝ k (chord.knotConfigurationIntegral (K 0) / 2) • chord.closedClass k := by
  show PowerSeries.coeff 1 (PowerSeries.mk (knotConfigurationTerm k (K 0))) = _
  rw [PowerSeries.coeff_mk, knotConfigurationTerm_one]
  rfl

/-- Value: the part of degree one is Gauss's double integral of the knot, halved, times the
chord. -/
theorem component_one_gauss
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
      (knotConfigurationSeries k K) =
        algebraMap ℝ k ((∫ u in Set.Ico 0 (2 * Real.pi), ∫ v in Set.Ico 0 (2 * Real.pi),
          Convergence.tripleDet (deriv (K 0) u) (deriv (K 0) v) (K 0 u - K 0 v) /
            (4 * Real.pi * ‖K 0 u - K 0 v‖ ^ 3)) / 2) • chord.closedClass k := by
  have hd : ∀ u, deriv (K 0) u ≠ 0 := fun u h => K.mfderiv_ne_zero 0 u (by
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [fderiv_eq_smul_deriv, h, smul_zero]
    rfl)
  rw [component_one, show chord = Diagram.singleChord from rfl,
    Universality.knotConfigurationIntegral_singleChord_eq (K.contMDiff 0).contDiff (K.periodic 0)
      hd fun u v h => (K.injective' 0 0 u v h).2]
  simp only [Universality.chordDensity_eq_gauss]

/-- Example: on the round circle `(cos t, 0, sin t)` the part of degree one is zero, Gauss's
integral of a plane curve being zero. -/
theorem component_one_roundUnknot :
    GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) 1
      (knotConfigurationSeries ℝ Kontsevich.roundUnknot) = 0 := by
  rw [component_one_gauss]
  have hc : ∀ u, (Kontsevich.roundUnknot 0 u) 1 = 0 ∧
      (deriv (Kontsevich.roundUnknot 0) u) 1 = 0 := fun u => by
    refine ⟨rfl, ?_⟩
    show (deriv Kontsevich.roundCurve u) 1 = 0
    rw [(Kontsevich.hasDerivAt_roundCurve u).deriv]
    rfl
  simp [Convergence.tripleDet, PiLp.sub_apply, hc]

/-- Property: on the knots isotopic to the round circle Gauss's integral takes every real value:
the part of degree one of the series is any given multiple of the chord. -/
theorem exists_isUnknot_component_one_eq (r : ℝ) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB Knot.unknot ∧
        GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
          (knotConfigurationSeries k K) = algebraMap ℝ k r • chord.closedClass k := by
  obtain ⟨K, hK, hr⟩ := ChordTwist.exists_isUnknot_integral_eq (2 * r)
  refine ⟨K, hK, ?_⟩
  rw [component_one, show chord.knotConfigurationIntegral (K 0) = 2 * r from hr]
  congr 2
  ring

/-- Property: **the series is no invariant of isotopy**: two knots isotopic to the round circle,
and so to each other, have different series. -/
theorem exists_isotopicB_series_ne :
    ∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ knotConfigurationSeries k K ≠ knotConfigurationSeries k K' := by
  obtain ⟨K, hK, h⟩ := exists_isUnknot_component_one_eq k 1
  obtain ⟨K', hK', h'⟩ := exists_isUnknot_component_one_eq k 0
  refine ⟨K, K', hK.trans hK'.symm, fun e => closedClass_chord_ne_zero k ?_⟩
  rw [e, h', map_zero, zero_smul, map_one, one_smul] at h
  exact h.symm

end Jacobi.KnotSeriesSanity

end
