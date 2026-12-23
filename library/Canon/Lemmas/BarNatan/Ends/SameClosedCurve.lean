/-
The closed curves of a smoothing of a composite tangle diagram with ends are, one to one, the closed
curves of the smoothing composed from the smoothings of its pieces.
-/
import Canon.Lemmas.BarNatan.Ends.WireEntry
import Canon.Lemmas.BarNatan.MovieSameCurve

/-!
# The closed curves of a composite diagram with ends

A tangle diagram is composed by an arc diagram `D` from tangle diagrams `P i` placed into its
holes.  A smoothing of the composite diagram and the smoothing that `D` composes from the
smoothings of the pieces have the same closed curves, and the relation
`BarNatan.ArcDiagram.SameClosedCurve` matches them one to one: both kinds of closed curves are
curves among all the marked points of `D`, of the pieces and of their smoothed crossings, and two
of them are matched exactly when they are the same curve there.

## Main results

* `BarNatan.ArcDiagram.partSubstLoop`: the closed curves through crossings of the composite
  diagram, the crossings being numbered by pairs.
* `BarNatan.ArcDiagram.sameClosedCurve_inl_inr_inr_iff`,
  `BarNatan.ArcDiagram.sameClosedCurve_inr_inr_inner_iff`,
  `BarNatan.ArcDiagram.sameClosedCurve_inr_inr_inr_inr_iff`: the clauses of `SameClosedCurve` about
  closed curves say that the two curves are the same curve among all marked points.
* `BarNatan.ArcDiagram.existsUnique_sameClosedCurve`: `SameClosedCurve` is a one-to-one matching.
-/

namespace BarNatan

namespace ArcDiagram

section SameClosedCurve

variable {d k : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) {hD : D.IsDrawable}
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

section State

variable (s : (D.wireAct hD P).State)

/-- The smoothing of the crossing `x.2` of the piece `x.1` in the state `s` of the composite
diagram. -/
def partCrossing (x : Σ i, Fin (P i).numCrossings) : Smoothing 4 :=
  crossingSmoothing ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x))

/-- The marked points of the composite diagram and of its smoothed crossings, as marked points
of the substituted arc diagram and of the smoothed crossings of the pieces. -/
def partSubstEnd : SubstEnd (Fin (D.wireAct hD P).numCrossings) (fun _ => 4) k (fun _ => Fin 0)
      (fun _ i => i.elim0) ≃
    SubstEnd (Σ i, Fin (P i).numCrossings) (fun _ => 4) k (fun _ => Fin 0)
      (fun _ i => i.elim0) :=
  reindexSubstEnd (ks := fun _ : Σ i, Fin (P i).numCrossings => 4) (k := k) finSigmaFinEquiv

/-- The renumbering of the crossings carries the arcs of the composite diagram and of its
smoothed crossings to the arcs of the substituted arc diagram and of the smoothed crossings of
the pieces. -/
theorem partSubstEnd_substArc
    (z : SubstEnd (Fin (D.wireAct hD P).numCrossings) (fun _ => 4) k (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    D.partSubstEnd P (substArc (D.wireAct hD P).arcs
        (fun c => (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) z) =
      substArc (D.subst fun i => (P i).arcs) (fun x => (D.partCrossing P s x).toArcDiagram)
        (D.partSubstEnd P z) := by
  rcases z with x | ⟨j, y⟩
  · exact congrArg Sum.inl (reindexEndSymm_reindexEnd finSigmaFinEquiv _)
  · have h : D.partCrossing P s (finSigmaFinEquiv.symm j) =
        crossingSmoothing ((D.wireAct hD P).oddOver j) (s j) :=
      congrArg (fun c => crossingSmoothing ((D.wireAct hD P).oddOver j) (s c))
        (finSigmaFinEquiv.apply_symm_apply j)
    exact congrArg (fun O : Smoothing 4 => (Sum.inr ⟨finSigmaFinEquiv.symm j,
      O.toArcDiagram.pair y⟩ : SubstEnd (Σ i, Fin (P i).numCrossings) (fun _ => 4) k
        (fun _ => Fin 0) (fun _ i => i.elim0))) h.symm

/-- The renumbering of the crossings commutes with the passage across the seam. -/
theorem partSubstEnd_substSeam
    (z : SubstEnd (Fin (D.wireAct hD P).numCrossings) (fun _ => 4) k (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    D.partSubstEnd P (substSeam z) = substSeam (D.partSubstEnd P z) :=
  reindexSubstEnd_substSeam (ks := fun _ : Σ i, Fin (P i).numCrossings => 4) (k := k)
    finSigmaFinEquiv z

/-- The closed curves through crossings of a smoothing of the composite diagram, as closed
curves of the smoothing obtained from the substituted arc diagram and the smoothed crossings of
the pieces. -/
noncomputable def partSubstLoop :
    ((D.wireAct hD P).arcs.SubstLoop fun c =>
        (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) ≃
      (D.subst fun i => (P i).arcs).SubstLoop fun x => (D.partCrossing P s x).toArcDiagram :=
  closedCurveEquiv _ _ _ _ (D.partSubstEnd P) (D.partSubstEnd_substArc P s)
    (D.partSubstEnd_substSeam P)

/-- A dart of a crossing of a piece lies on a closed curve of the substituted picture exactly
when, as a dart of the composite diagram, it lies on the corresponding closed curve. -/
theorem mk_dart_eq_partSubstLoop_iff (x : Σ i, Fin (P i).numCrossings) (p : Fin 4)
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) :
    Quotient.mk _ (Sum.inl (Sum.inr ⟨x, p⟩)) = (D.partSubstLoop P s γ).1 ↔
      Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv x, p⟩)) = γ.1 := by
  have h : D.partSubstEnd (hD := hD) P (Sum.inl (Sum.inr ⟨finSigmaFinEquiv x, p⟩)) =
      Sum.inl (Sum.inr ⟨x, p⟩) :=
    congrArg (fun y : Σ i, Fin (P i).numCrossings =>
      (Sum.inl (Sum.inr ⟨y, p⟩) : SubstEnd (Σ i, Fin (P i).numCrossings) (fun _ => 4) k
        (fun _ => Fin 0) (fun _ i => i.elim0))) (finSigmaFinEquiv.symm_apply_apply x)
  rw [← h]
  exact mk_eq_closedCurveEquiv_iff _ _ _ _ (D.partSubstEnd P) (D.partSubstEnd_substArc P s)
    (D.partSubstEnd_substSeam P) _ γ

/-- A closed arc of the composite diagram and a composed closed curve are the same curve exactly
when the closed arc is numbered as a closed curve made of arcs of `D` and of the pieces that
lies on the curve, among all marked points, of the composed curve. -/
theorem sameClosedCurve_inl_inr_inr_iff (n : Fin (D.wireAct hD P).arcs.loops)
    (δ : D.SubstLoop fun i => ((P i).smoothing (D.partState P s i)).toArcDiagram) :
    D.SameClosedCurve P ν s (Sum.inl n) (Sum.inr (Sum.inr δ)) ↔
      ∃ q : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)),
        (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops + q ∧
        flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inr (ν q)) =
          nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inl δ) := by
  have key := fun q => flatLoopClass_inr_eq_nestLoopClass_inl_iff D (fun i => (P i).arcs)
    (D.partCrossing P s) (fun i Q q => (P i).planar.smoothing_pair Q q) (ν q) δ
  constructor
  · rintro ⟨q, z, h1, h2, h3⟩
    exact ⟨q, h1, (key q).2 ⟨z, h2, h3⟩⟩
  · rintro ⟨q, h1, h2⟩
    obtain ⟨z, h3, h4⟩ := (key q).1 h2
    exact ⟨q, z, h1, h3, h4⟩

/-- A closed curve through crossings of the composite diagram and a closed curve of the
smoothing of the piece `i` are the same curve exactly when they lie on one curve among all
marked points. -/
theorem sameClosedCurve_inr_inr_inner_iff
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) (i : Fin d)
    (δ : (P i).arcs.SubstLoop fun c =>
      (crossingSmoothing ((P i).oddOver c) (D.partState P s i c)).toArcDiagram) :
    D.SameClosedCurve P ν s (Sum.inr (Sum.inr γ)) (Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩)) ↔
      flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inl (D.partSubstLoop P s γ)) =
        nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inr ⟨i, δ⟩) := by
  refine Iff.trans ?_ (flatLoopClass_inl_eq_nestLoopClass_inr_iff D (fun i => (P i).arcs)
    (D.partCrossing P s) (fun i Q q => (P i).planar.smoothing_pair Q q)
    (D.partSubstLoop P s γ) i δ).symm
  constructor
  · rintro ⟨c, p, h1, h2⟩
    exact ⟨c, p, (D.mk_dart_eq_partSubstLoop_iff P s ⟨i, c⟩ p γ).2 h1, h2⟩
  · rintro ⟨c, p, h1, h2⟩
    exact ⟨c, p, (D.mk_dart_eq_partSubstLoop_iff P s ⟨i, c⟩ p γ).1 h1, h2⟩

/-- A closed curve through crossings of the composite diagram and a composed closed curve are
the same curve exactly when they lie on one curve among all marked points. -/
theorem sameClosedCurve_inr_inr_inr_inr_iff
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram)
    (δ : D.SubstLoop fun i => ((P i).smoothing (D.partState P s i)).toArcDiagram) :
    D.SameClosedCurve P ν s (Sum.inr (Sum.inr γ)) (Sum.inr (Sum.inr δ)) ↔
      flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inl (D.partSubstLoop P s γ)) =
        nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inl δ) := by
  refine Iff.trans ?_ (flatLoopClass_inl_eq_nestLoopClass_inl_iff D (fun i => (P i).arcs)
    (D.partCrossing P s) (fun i Q q => (P i).planar.smoothing_pair Q q)
    (D.partSubstLoop P s γ) δ).symm
  constructor
  · rintro ⟨i, c, p, z, h1, h2, h3⟩
    exact ⟨i, c, p, z, (D.mk_dart_eq_partSubstLoop_iff P s ⟨i, c⟩ p γ).2 h1, h2, h3⟩
  · rintro ⟨i, c, p, z, h1, h2, h3⟩
    exact ⟨i, c, p, z, (D.mk_dart_eq_partSubstLoop_iff P s ⟨i, c⟩ p γ).1 h1, h2, h3⟩

end State

/-- `SameClosedCurve` matches the closed curves of the smoothing of a composite diagram one to one
with the closed curves of the smoothing composed from the smoothings of the pieces: closed arcs
correspond by their numbers, and closed curves correspond when they are the same curve among
all marked points. -/
theorem existsUnique_sameClosedCurve (s : (D.wireAct hD P).State) :
    (∀ l, ∃! l', D.SameClosedCurve P ν s l l') ∧ ∀ l', ∃! l, D.SameClosedCurve P ν s l l' := by
  have hE : ∀ i Q q, ((P i).arcs.smoothing Q).pair q = (P i).arcs.smoothingPair Q q :=
    fun i Q q => (P i).planar.smoothing_pair Q q
  have hΦ := flatLoopClass_curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE
  have hfi := flatLoopClass_injective D (fun i => (P i).arcs) (D.partCrossing P s)
  have hni := nestLoopClass_injective D (fun i => (P i).arcs) (D.partCrossing P s) hE
  have hne := flatLoopClass_inr_ne_nestLoopClass_inr D (fun i => (P i).arcs)
    (D.partCrossing P s) hE
  have hsymm : ∀ c, flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) c =
      nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE).symm c) := by
    intro c
    rw [← hΦ, Equiv.apply_symm_apply]
  constructor
  · rintro (n | u | γ)
    · by_cases h1 : (n : ℕ) < D.loops
      · refine ⟨Sum.inl ⟨n, h1⟩, rfl, ?_⟩
        rintro (l0 | ⟨i, m | u | δ⟩ | δ) h
        · exact congrArg Sum.inl (Fin.ext (h : (n : ℕ) = l0).symm)
        · have h' : (n : ℕ) =
              D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) := h
          omega
        · exact u.2.elim0
        · exact h.elim
        · obtain ⟨q, z, h2, -⟩ := h
          omega
      · by_cases h2 : (n : ℕ) < D.loops + ∑ i, (P i).arcs.loops
        · obtain ⟨⟨i0, m0⟩, hx⟩ : ∃ x : Σ i, Fin (P i).arcs.loops,
              (n : ℕ) = D.loops + (finSigmaFinEquiv x : ℕ) := by
            refine ⟨finSigmaFinEquiv.symm ⟨n - D.loops, by omega⟩, ?_⟩
            rw [Equiv.apply_symm_apply]
            show (n : ℕ) = D.loops + (n - D.loops)
            omega
          refine ⟨Sum.inr (Sum.inl ⟨i0, Sum.inl m0⟩), hx, ?_⟩
          rintro (l0 | ⟨i, m | u | δ⟩ | δ) h
          · have h' : (n : ℕ) = l0 := h
            have := l0.isLt
            omega
          · have h' : (n : ℕ) =
                D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) := h
            have h3 : (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) = ⟨i0, m0⟩ :=
              finSigmaFinEquiv.injective (Fin.ext (by omega))
            cases h3
            rfl
          · exact u.2.elim0
          · exact h.elim
          · obtain ⟨q, z, h3, -⟩ := h
            omega
        · have h3 : (n : ℕ) < D.loops + ∑ i, (P i).arcs.loops +
              Fintype.card (D.SubstLoop fun i => (P i).arcs) := n.isLt
          obtain ⟨q, hq⟩ : ∃ q : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)),
              (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops + q :=
            ⟨⟨n - D.loops - ∑ i, (P i).arcs.loops, by omega⟩, by
              show (n : ℕ) = _ + _ + (n - D.loops - ∑ i, (P i).arcs.loops)
              omega⟩
          have h4 := hsymm (Sum.inr (ν q))
          rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE).symm
            (Sum.inr (ν q)) with δ | ⟨i, δ⟩
          · rw [hc] at h4
            refine ⟨Sum.inr (Sum.inr δ),
              (D.sameClosedCurve_inl_inr_inr_iff P ν s n δ).2 ⟨q, hq, h4⟩, ?_⟩
            rintro (l0 | ⟨i, m | u | δ'⟩ | δ') h
            · have h' : (n : ℕ) = l0 := h
              have := l0.isLt
              omega
            · have h' : (n : ℕ) =
                  D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) := h
              have := (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops)).isLt
              omega
            · exact u.2.elim0
            · exact h.elim
            · obtain ⟨q', h5, h6⟩ := (D.sameClosedCurve_inl_inr_inr_iff P ν s n δ').1 h
              obtain rfl : q' = q := Fin.ext (by omega)
              exact congrArg (fun x => Sum.inr (Sum.inr x))
                (Sum.inl_injective (hni (h6.symm.trans h4)))
          · rw [hc] at h4
            exact absurd h4 (hne (ν q) i δ)
    · exact u.2.elim0
    · have h4 := hsymm (Sum.inl (D.partSubstLoop P s γ))
      rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE).symm
        (Sum.inl (D.partSubstLoop P s γ)) with δ | ⟨i, δ⟩
      · rw [hc] at h4
        refine ⟨Sum.inr (Sum.inr δ), (D.sameClosedCurve_inr_inr_inr_inr_iff P ν s γ δ).2 h4, ?_⟩
        rintro (l0 | ⟨i, m | u | δ'⟩ | δ') h
        · exact h.elim
        · exact h.elim
        · exact u.2.elim0
        · have h5 := (D.sameClosedCurve_inr_inr_inner_iff P ν s γ i δ').1 h
          exact absurd (hni (h5.symm.trans h4)) Sum.inr_ne_inl
        · have h5 := (D.sameClosedCurve_inr_inr_inr_inr_iff P ν s γ δ').1 h
          exact congrArg (fun x => Sum.inr (Sum.inr x))
            (Sum.inl_injective (hni (h5.symm.trans h4)))
      · rw [hc] at h4
        refine ⟨Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩),
          (D.sameClosedCurve_inr_inr_inner_iff P ν s γ i δ).2 h4, ?_⟩
        rintro (l0 | ⟨i', m | u | δ'⟩ | δ') h
        · exact h.elim
        · exact h.elim
        · exact u.2.elim0
        · have h5 := (D.sameClosedCurve_inr_inr_inner_iff P ν s γ i' δ').1 h
          have h6 := Sum.inr_injective (hni (h5.symm.trans h4))
          cases h6
          rfl
        · have h5 := (D.sameClosedCurve_inr_inr_inr_inr_iff P ν s γ δ').1 h
          exact absurd (hni (h5.symm.trans h4)) Sum.inl_ne_inr
  · rintro (l0 | ⟨i, m | u | δ⟩ | δ)
    · have hl : (l0 : ℕ) < D.loops + ∑ i, (P i).arcs.loops +
          Fintype.card (D.SubstLoop fun i => (P i).arcs) := by
        have := l0.isLt
        omega
      refine ⟨Sum.inl ⟨l0, hl⟩, rfl, ?_⟩
      rintro (n | u | γ) h
      · exact congrArg Sum.inl (Fin.ext (h : (n : ℕ) = l0))
      · exact u.2.elim0
      · exact h.elim
    · have hm : D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) <
          D.loops + ∑ i, (P i).arcs.loops +
            Fintype.card (D.SubstLoop fun i => (P i).arcs) := by
        have := (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops)).isLt
        omega
      refine ⟨Sum.inl ⟨_, hm⟩, rfl, ?_⟩
      rintro (n | u | γ) h
      · exact congrArg Sum.inl (Fin.ext (h : (n : ℕ) = _))
      · exact u.2.elim0
      · exact h.elim
    · exact u.2.elim0
    · have h4 := hΦ (Sum.inr ⟨i, δ⟩)
      rcases hc : curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE
        (Sum.inr ⟨i, δ⟩) with γ₀ | γ'
      · rw [hc] at h4
        have h4' : flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s)
            (Sum.inl (D.partSubstLoop P s ((D.partSubstLoop P s).symm γ₀))) =
            nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inr ⟨i, δ⟩) := by
          rw [Equiv.apply_symm_apply]
          exact h4
        refine ⟨Sum.inr (Sum.inr ((D.partSubstLoop P s).symm γ₀)),
          (D.sameClosedCurve_inr_inr_inner_iff P ν s _ i δ).2 h4', ?_⟩
        rintro (n | u | γ) h
        · exact h.elim
        · exact u.2.elim0
        · have h5 := (D.sameClosedCurve_inr_inr_inner_iff P ν s γ i δ).1 h
          have h6 : D.partSubstLoop P s γ = γ₀ := Sum.inl_injective (hfi (h5.trans h4.symm))
          rw [← h6, Equiv.symm_apply_apply]
      · rw [hc] at h4
        exact absurd h4 (hne γ' i δ)
    · have h4 := hΦ (Sum.inl δ)
      rcases hc : curveLoopEquiv D (fun i => (P i).arcs) (D.partCrossing P s) hE
        (Sum.inl δ) with γ₀ | γ'
      · rw [hc] at h4
        have h4' : flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s)
            (Sum.inl (D.partSubstLoop P s ((D.partSubstLoop P s).symm γ₀))) =
            nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inl δ) := by
          rw [Equiv.apply_symm_apply]
          exact h4
        refine ⟨Sum.inr (Sum.inr ((D.partSubstLoop P s).symm γ₀)),
          (D.sameClosedCurve_inr_inr_inr_inr_iff P ν s _ δ).2 h4', ?_⟩
        rintro (n | u | γ) h
        · obtain ⟨q, -, h6⟩ := (D.sameClosedCurve_inl_inr_inr_iff P ν s n δ).1 h
          exact absurd (hfi (h6.trans h4.symm)) Sum.inr_ne_inl
        · exact u.2.elim0
        · have h5 := (D.sameClosedCurve_inr_inr_inr_inr_iff P ν s γ δ).1 h
          have h6 : D.partSubstLoop P s γ = γ₀ := Sum.inl_injective (hfi (h5.trans h4.symm))
          rw [← h6, Equiv.symm_apply_apply]
      · rw [hc] at h4
        have h4' : flatLoopClass D (fun i => (P i).arcs) (D.partCrossing P s)
            (Sum.inr (ν (ν.symm γ'))) =
            nestLoopClass D (fun i => (P i).arcs) (D.partCrossing P s) (Sum.inl δ) := by
          rw [Equiv.apply_symm_apply]
          exact h4
        have hq : D.loops + ∑ i, (P i).arcs.loops + (ν.symm γ' : ℕ) <
            D.loops + ∑ i, (P i).arcs.loops +
              Fintype.card (D.SubstLoop fun i => (P i).arcs) := by
          have := (ν.symm γ').isLt
          omega
        refine ⟨Sum.inl ⟨_, hq⟩,
          (D.sameClosedCurve_inl_inr_inr_iff P ν s _ δ).2 ⟨ν.symm γ', rfl, h4'⟩, ?_⟩
        rintro (n | u | γ) h
        · obtain ⟨q', h5, h6⟩ := (D.sameClosedCurve_inl_inr_inr_iff P ν s n δ).1 h
          have h7 : ν q' = γ' := Sum.inr_injective (hfi (h6.trans h4.symm))
          have h8 : q' = ν.symm γ' := by rw [← h7, Equiv.symm_apply_apply]
          exact congrArg Sum.inl (Fin.ext (by rw [h5, h8]))
        · exact u.2.elim0
        · have h5 := (D.sameClosedCurve_inr_inr_inr_inr_iff P ν s γ δ).1 h
          exact absurd (hfi (h5.trans h4.symm)) Sum.inl_ne_inr

end SameClosedCurve

end ArcDiagram

end BarNatan
