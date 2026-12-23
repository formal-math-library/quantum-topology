/-
Marked diagrams with the same curves and the same or opposite marked corners, and isotopies.
-/
import Canon.Lemmas.Diagram.MarkedOverCount
import Canon.Lemmas.Skein.MarkedReidemeister.Symmetry

/-!
# Opposite marked corners and isotopies

The marked corner at a vertex of a marked diagram says which branch passes over; the opposite
corner says the same.  Two marked diagrams are flip equivalent
(`Diagram.MarkedDiagram.FlipEquivalent`) if they have the same curves and at every vertex the same
or the opposite marked corner.  This file shows that flip equivalence is an equivalence relation
which keeps the signs of the vertices and the upper branches, that it is carried along by isotopies
of the surface, and that isotopy up to flip equivalence is an equivalence relation.

* `ComplementaryLemmas.FlipEquivalent.refl`, `symm`, `trans`.
* `ComplementaryLemmas.FlipEquivalent.selfSign_eq`, `tait_eq`, `overIn_iff`, `overPoints_eq`: what two flip
  equivalent diagrams have in common.
* `ComplementaryLemmas.FlipEquivalent.exists_isotopicVia`: a flip is carried through an isotopy.
* `ComplementaryLemmas.exists_isotopicVia_flipEquivalent_refl`, `exists_isotopicVia_flipEquivalent_symm`,
  `exists_isotopicVia_flipEquivalent_trans`: isotopy up to flip equivalence.
-/

open scoped Manifold ContDiff

namespace ComplementaryLemmas

open Diagram Diagram.MarkedDiagram Diagram.PlaneDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {m n n' n'' : ℕ}

/-! ### Flip equivalence -/

namespace FlipEquivalent

/-- Every marked diagram is flip equivalent to itself. -/
theorem refl (D : MarkedDiagram J F n) : D.FlipEquivalent D :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => Or.inl ⟨Iff.rfl, Iff.rfl⟩⟩

/-- Flip equivalence, by the signs of the vertices: the curves are the same, and at every vertex
the marked corner is bounded by two half-branches of the same kind in both diagrams or in none. -/
theorem iff_signs {D D' : MarkedDiagram J F n} : D.FlipEquivalent D' ↔ (∀ i s, D' i s = D i s) ∧
    ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ((D'.IsAhead i s ↔ D'.IsAhead j t) ↔ (D.IsAhead i s ↔ D.IsAhead j t)) := by
  refine and_congr_right fun _ => forall₄_congr fun i j s t => forall₂_congr fun _ _ => ?_
  tauto

variable {D D' D'' : MarkedDiagram J F n}

/-- Flip equivalence is symmetric. -/
theorem symm (h : D.FlipEquivalent D') : D'.FlipEquivalent D := by
  rw [iff_signs] at h ⊢
  refine ⟨fun i s => (h.1 i s).symm, fun i j s t hst hne => (h.2 i j s t ?_ hne).symm⟩
  rwa [← h.1, ← h.1]

/-- Flip equivalence is transitive. -/
theorem trans (h : D.FlipEquivalent D') (h' : D'.FlipEquivalent D'') : D.FlipEquivalent D'' := by
  rw [iff_signs] at h h' ⊢
  refine ⟨fun i s => (h'.1 i s).trans (h.1 i s), fun i j s t hst hne =>
    (h'.2 i j s t ?_ hne).trans (h.2 i j s t hst hne)⟩
  rwa [h.1, h.1]

/-- Flip equivalent diagrams have vertices of the same signs. -/
theorem selfSign_eq (h : D.FlipEquivalent D') (i : Fin n) (x : F) :
    D.selfSign i x = D'.selfSign i x :=
  h.mixedSign_eq i i x

/-- Flip equivalent diagrams have the same Tait numbers. -/
theorem tait_eq (h : D.FlipEquivalent D') (i : Fin n) : D.tait i = D'.tait i :=
  h.mixedTait_eq i i

/-- At a vertex, flip equivalent diagrams have the same upper branch, read by any map `e` from the
surface to the plane. -/
theorem planeDet_pos_iff (h : D.FlipEquivalent D') (e : F → EuclideanSpace ℝ (Fin 2)) {i j : Fin n}
    {s t : ℝ} (hst : D i s = D j t) :
    0 < planeDet (D'.aheadSign i s • deriv (fun u => e (D' i u)) s)
        (D'.aheadSign j t • deriv (fun u => e (D' j u)) t) ↔
      0 < planeDet (D.aheadSign i s • deriv (fun u => e (D i u)) s)
        (D.aheadSign j t • deriv (fun u => e (D j u)) t) := by
  by_cases hne : SameParam i j s t
  · exact iff_of_false (fun h => not_sameParam_of_planeDet_pos h hne)
      fun h => not_sameParam_of_planeDet_pos h hne
  have hf : ∀ k, D' k = D k := fun k => funext (h.1 k)
  have keep : ∀ k u, (D'.IsAhead k u ↔ D.IsAhead k u) → D'.aheadSign k u = D.aheadSign k u :=
    fun k u h => by
      by_cases hu : D.IsAhead k u
      · simp [aheadSign, hu, h.2 hu]
      · simp [aheadSign, hu, mt h.1 hu]
  have change : ∀ k u, (D'.IsAhead k u ↔ ¬ D.IsAhead k u) →
      D'.aheadSign k u = -1 * D.aheadSign k u := fun k u h => by
    by_cases hu : D.IsAhead k u
    · simp [aheadSign, hu, mt h.1 (not_not.2 hu)]
    · simp [aheadSign, hu, h.2 hu]
  rw [hf, hf]
  rcases h.2 i j s t hst hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [keep i s h1, keep j t h2]
  · rw [change i s h1, change j t h2, mul_smul, mul_smul, PlaneDiagram.planeDet_smul_smul,
      neg_one_mul, neg_neg, one_mul]

/-- Flip equivalent diagrams have the same upper branches. -/
theorem overIn_iff (h : D.FlipEquivalent D')
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {i j : Fin n} {s t : ℝ}
    (hst : D i s = D j t) : D'.OverIn e i s j t ↔ D.OverIn e i s j t :=
  planeDet_pos_iff h e hst

/-- In flip equivalent diagrams of the plane a component passes over another at the same points. -/
theorem overPoints_eq
    {D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    (h : D.FlipEquivalent D') (i j : Fin n) : D'.overPoints i j = D.overPoints i j := by
  ext x
  refine exists₂_congr fun s t => ?_
  rw [h.1, h.1]
  exact and_congr_right fun hs => and_congr_right fun ht =>
    planeDet_pos_iff h id (hs.trans ht.symm)

/-! ### Renumbering, reversal and isotopies -/

/-- Flip equivalence is kept when the components are renumbered. -/
theorem reindex (h : D.FlipEquivalent D') (e : Fin m ≃ Fin n) :
    (D.reindex e).FlipEquivalent (D'.reindex e) :=
  ⟨fun i s => h.1 (e i) s, fun i j s t hst hne =>
    h.2 (e i) (e j) s t hst fun h' => hne ⟨e.injective h'.1, h'.2⟩⟩

/-- Flip equivalence is kept when the same components are reversed. -/
theorem reorient (h : D.FlipEquivalent D') (ε : Fin n → Bool) :
    (D.reorient ε).FlipEquivalent (D'.reorient ε) := by
  refine ⟨fun i s => h.1 i _, fun i j s t hst hne => ?_⟩
  have hne' : ¬ SameParam i j (flipParam (ε i) s) (flipParam (ε j) t) :=
    fun h' => hne ((sameParam_flipParam ε).1 h')
  have mark : ∀ {G : MarkedDiagram J F n}, G i (flipParam (ε i) s) = G j (flipParam (ε j) t) →
      ((G.reorient ε).IsAhead i s ↔ (G.IsAhead i (flipParam (ε i) s) ↔ ε i = false)) ∧
      ((G.reorient ε).IsAhead j t ↔ (G.IsAhead j (flipParam (ε j) t) ↔ ε j = false)) :=
    fun hG => ⟨and_iff_right ⟨j, _, hG, hne'⟩,
      and_iff_right ⟨i, _, hG.symm, fun h' => hne' h'.symm⟩⟩
  obtain ⟨h1, h2⟩ := mark (G := D) hst
  obtain ⟨h3, h4⟩ := mark (G := D') (by rw [h.1, h.1]; exact hst)
  rw [h1, h2, h3, h4]
  rcases h.2 i j _ _ hst hne' with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5, h6]
  · exact Or.inl ⟨Iff.rfl, Iff.rfl⟩
  · exact Or.inr ⟨not_iff.symm, not_iff.symm⟩

/-- A flip is carried through an isotopy which keeps the numbering and the directions. -/
theorem exists_orientedIsotopic {X : MarkedDiagram J F n} (h : D.FlipEquivalent D')
    (hX : D.OrientedIsotopic X) : ∃ X', D'.OrientedIsotopic X' ∧ X.FlipEquivalent X' := by
  obtain ⟨φ, hφ, hiso, hmark⟩ := hX
  have hf : ∀ k, D' k = D k := fun k => funext (h.1 k)
  refine ⟨{ X with
    IsAhead := fun i t => D'.IsAhead i (φ i t)
    isAhead_periodic' := fun i t => by rw [(hφ i).2.1, D'.isAhead_periodic]
    isAhead_crossing' := fun i s hs => by
      refine (vertex_iff_of_smoothAmbientIsotopic hφ hiso i s).2 ?_
      obtain ⟨j, t, h1, h2⟩ := D'.isAhead_crossing hs
      exact ⟨j, t, by rw [← hf, ← hf, h1], h2⟩ }, ⟨φ, hφ, ?_, fun _ _ => Iff.rfl⟩,
    fun _ _ => rfl, fun i j s t hst hne => ?_⟩
  · simp only [hf]
    exact hiso
  · rw [hmark, hmark]
    exact h.2 i j _ _ ((hiso.apply_eq_iff (x := (i, s)) (y := (j, t))).1 hst)
      fun h' => hne ((sameParam_reparam_iff hφ).1 h')

/-- **A flip is carried through an isotopy.**  If `D'` has the curves of `D` and the same or
opposite marked corners, and an isotopy carries `D` onto `X`, then it carries `D'` onto a diagram
which has the curves of `X` and the same or opposite marked corners. -/
theorem exists_isotopicVia {X : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'}
    (h : D.FlipEquivalent D') (hX : D.IsotopicVia e X) :
    ∃ X', D'.IsotopicVia e X' ∧ X.FlipEquivalent X' := by
  obtain ⟨ε, hX⟩ := isotopicVia_iff.1 hX
  obtain ⟨Y, h1, h2⟩ := exists_orientedIsotopic h hX
  refine ⟨(Y.reorient ε).reindex e.symm, isotopicVia_iff.2 ⟨ε, ?_⟩, ?_⟩
  · rwa [reindex_reindex', Equiv.self_trans_symm, reindex_refl', reorient_reorient']
  · have := reindex (reorient h2 ε) e.symm
    rwa [reorient_reorient', reindex_reindex', Equiv.symm_trans_self, reindex_refl'] at this

end FlipEquivalent

/-- The inverse of an isotopy which keeps the numbering and the directions. -/
theorem orientedIsotopic_symm {D D' : MarkedDiagram J F n} (h : D.OrientedIsotopic D') :
    D'.OrientedIsotopic D := by
  obtain ⟨φ, hφ, hiso, hmark⟩ := h
  have hinv : ∀ i t, φ i (Function.invFun (φ i) t) = t := fun i => (hφ i).apply_invFun
  refine ⟨fun i => Function.invFun (φ i), fun i => (hφ i).invFun, ?_, fun i t => ?_⟩
  · have := hiso.symm.comp_right fun x : Fin n × ℝ => (x.1, Function.invFun (φ x.1) x.2)
    simpa only [Function.comp_def, hinv] using this
  · rw [hmark, hinv]

/-- The inverse of an isotopy. -/
theorem isotopicVia_symm {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') : D'.IsotopicVia e.symm D := by
  obtain ⟨ε, h⟩ := isotopicVia_iff.1 h
  have := ((orientedIsotopic_symm h).reindex e.symm).reorient fun j => ε (e.symm j)
  rw [reorient_reindex_symm_reorient_reindex] at this
  exact isotopicVia_iff.2 ⟨_, this⟩

/-! ### Isotopy up to flip equivalence -/

/-- Isotopy up to flip equivalence is reflexive. -/
theorem exists_isotopicVia_flipEquivalent_refl (D : MarkedDiagram J F n) :
    ∃ Z, D.IsotopicVia (Equiv.refl (Fin n)) Z ∧ Z.FlipEquivalent D := by
  have := D.isManifold
  have := D.t2Space
  exact ⟨D, (OrientedIsotopic.refl D).isotopicVia, FlipEquivalent.refl D⟩

/-- Isotopy up to flip equivalence is symmetric, with the inverse correspondence of components. -/
theorem exists_isotopicVia_flipEquivalent_symm {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : ∃ Z, D.IsotopicVia e Z ∧ Z.FlipEquivalent D') :
    ∃ Z, D'.IsotopicVia e.symm Z ∧ Z.FlipEquivalent D := by
  obtain ⟨Z, h1, h2⟩ := h
  obtain ⟨X, h3, h4⟩ := FlipEquivalent.exists_isotopicVia h2 (isotopicVia_symm h1)
  exact ⟨X, h3, FlipEquivalent.symm h4⟩

/-- Isotopy up to flip equivalence is transitive, with the composite correspondence of
components. -/
theorem exists_isotopicVia_flipEquivalent_trans {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {D'' : MarkedDiagram J F n''} {e : Fin n ≃ Fin n'}
    {e' : Fin n' ≃ Fin n''} (h : ∃ Z, D.IsotopicVia e Z ∧ Z.FlipEquivalent D')
    (h' : ∃ Z, D'.IsotopicVia e' Z ∧ Z.FlipEquivalent D'') :
    ∃ Z, D.IsotopicVia (e.trans e') Z ∧ Z.FlipEquivalent D'' := by
  obtain ⟨Z, h1, h2⟩ := h
  obtain ⟨Z', h3, h4⟩ := h'
  obtain ⟨X, h5, h6⟩ := FlipEquivalent.exists_isotopicVia (FlipEquivalent.symm h2) h3
  exact ⟨X, h1.trans' h5, FlipEquivalent.trans (FlipEquivalent.symm h6) h4⟩

end ComplementaryLemmas
