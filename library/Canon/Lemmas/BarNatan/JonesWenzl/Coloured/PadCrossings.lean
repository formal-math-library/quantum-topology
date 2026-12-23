/-
Crossings, words of crossings and crossingless tangles with straight strands added.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadStack
import Canon.Lemmas.BarNatan.JonesWenzl.DoubleSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits

/-!
# Crossings and diagrams with added strands

When straight strands are added, a crossing becomes the crossing of the corresponding places, a
crossingless tangle becomes the tangle with these strands, and so the complex of a braid word
becomes that of the renumbered word.

## Main results

* `BarNatan.nonempty_padArcs_signedCrossing`: crossings, in any places.
* `BarNatan.nonempty_padArcs_ofDiagram`: crossingless tangles.
* `BarNatan.nonempty_padArcs_braidWordComplex`, `BarNatan.nonempty_padRight_braidWord`:
  words of crossings.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram
open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ}

/-! ### Crossings -/

section Crossing

variable {n l N : ℕ} (σ : Fin n ⊕ Fin l ≃ Fin N) {i i' : ℕ} {h : i + 1 < n} {h' : i' + 1 < N}

/-- A point of the hole of a crossing goes, through the added strands, to its place. -/
theorem padPair_crossPos (h₀ : σ (Sum.inl ⟨i, by omega⟩) = ⟨i', by omega⟩)
    (h₁ : σ (Sum.inl ⟨i + 1, h⟩) = ⟨i' + 1, h'⟩) (p : Fin 4) :
    padPair σ σ (Sum.inr ⟨0, boundaryEquiv n n (crossPos i h p)⟩) =
      Sum.inl (boundaryEquiv N N (crossPos i' h' p)) := by
  fin_cases p <;> simp [crossPos, padPair, h₀, h₁]

/-- The arcs of a crossing with added strands are those of the crossing of the new places. -/
theorem crossingArcs_pair_pad (h₀ : σ (Sum.inl ⟨i, by omega⟩) = ⟨i', by omega⟩)
    (h₁ : σ (Sum.inl ⟨i + 1, h⟩) = ⟨i' + 1, h'⟩) (x) :
    (crossingArcs i' h').pair (oneJoin x) =
      oneJoin (((padArcs σ σ).subst fun _ => crossingArcs i h).pair x) := by
  refine joinEnd_pair_of_rel (D := padArcs σ σ) (E := fun _ => crossingArcs i h) (fun x => ?_) x
  have hole : ∀ p, SubstRel (padArcs σ σ) (fun _ : Fin 1 => crossingArcs i h)
      (substIncl (Sum.inl (boundaryEquiv N N (crossPos i' h' p))))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, p⟩)) := fun p =>
    ((substRel_arc (E := fun _ => crossingArcs i h) (0 : Fin 1)
      (crossingArcs_pair_hole i h p)).trans
        (substRel_rim_out (padPair_crossPos σ h₀ h₁ p))).symm
  have straight : ∀ u : Fin N, (u : ℕ) ≠ i' → (u : ℕ) ≠ i' + 1 →
      SubstRel (padArcs σ σ) (fun _ : Fin 1 => crossingArcs i h)
        (substIncl (Sum.inl (boundaryEquiv N N (Sum.inl u))))
        (substIncl (Sum.inl (boundaryEquiv N N (Sum.inr u)))) := by
    intro u hu₀ hu₁
    obtain ⟨s | t, rfl⟩ := σ.surjective u
    · have hs₀ : (s : ℕ) ≠ i := fun e => hu₀
        (by rw [show s = ⟨i, by omega⟩ from Fin.ext e, h₀])
      have hs₁ : (s : ℕ) ≠ i + 1 := fun e => hu₁
        (by rw [show s = ⟨i + 1, h⟩ from Fin.ext e, h₁])
      exact ((substRel_rim_out (padPair_hole_bottom σ σ s)).symm.trans
        (substRel_arc (E := fun _ => crossingArcs i h) (0 : Fin 1)
          (crossingArcs_pair_straight i h s hs₀ hs₁).1)).trans
            (substRel_rim_out (padPair_hole_top σ σ s))
    · exact substRel_out_out (padPair_new_bottom σ σ t)
  rcases x with q | ⟨⟨i₀, j₀⟩, p⟩
  · obtain ⟨s, rfl⟩ := (boundaryEquiv N N).surjective q
    by_cases hs : ∃ p, crossPos i' h' p = s
    · obtain ⟨p, rfl⟩ := hs
      exact ⟨_, Sum.inr ⟨⟨0, 0⟩, p⟩, Or.inl rfl, hole p, crossingArcs_pair_pos i' h' p⟩
    · push Not at hs
      rcases s with u | u
      · have hu₀ : (u : ℕ) ≠ i' := fun e => hs 0 (congrArg Sum.inl (Fin.ext e.symm))
        have hu₁ : (u : ℕ) ≠ i' + 1 := fun e => hs 1 (congrArg Sum.inl (Fin.ext e.symm))
        exact ⟨_, Sum.inl (boundaryEquiv N N (Sum.inr u)), Or.inl rfl,
          straight u hu₀ hu₁, (crossingArcs_pair_straight i' h' u hu₀ hu₁).1⟩
      · have hu₀ : (u : ℕ) ≠ i' := fun e => hs 3 (congrArg Sum.inr (Fin.ext e.symm))
        have hu₁ : (u : ℕ) ≠ i' + 1 := fun e => hs 2 (congrArg Sum.inr (Fin.ext e.symm))
        exact ⟨Sum.inl (boundaryEquiv N N (Sum.inl u)), _, Or.inr rfl,
          straight u hu₀ hu₁, (crossingArcs_pair_straight i' h' u hu₀ hu₁).1⟩
  · obtain rfl : i₀ = 0 := Subsingleton.elim _ _
    obtain rfl : j₀ = 0 := Subsingleton.elim _ _
    exact ⟨_, Sum.inr ⟨⟨0, 0⟩, p⟩, Or.inr rfl, hole p, crossingArcs_pair_pos i' h' p⟩

/-- A crossing with added strands closes no curve. -/
theorem padArcs_subst_crossingArcs_loops :
    ((padArcs σ σ).subst fun _ => crossingArcs i h).loops = 0 := by
  rw [subst_loops_of_rel]
  · exact (zero_add _).trans (Finset.sum_eq_zero fun _ _ => rfl)
  · intro k p
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain ⟨s | s, rfl⟩ := (boundaryEquiv n n).surjective p
    · exact ⟨_, substRel_rim_out (padPair_hole_bottom σ σ s)⟩
    · exact ⟨_, substRel_rim_out (padPair_hole_top σ σ s)⟩

variable (hσ : (padArcs σ σ).IsDrawable)

variable (R) in
/-- Adding strands to the operation of a crossing gives that of the crossing of the new places. -/
def crossingPadIso (h₀ : σ (Sum.inl ⟨i, by omega⟩) = ⟨i', by omega⟩)
    (h₁ : σ (Sum.inl ⟨i + 1, h⟩) = ⟨i' + 1, h'⟩) :
    oneHoleOp (R := R) (crossingArcs i h) (isDrawable_crossingArcs i h) ⋙
        oneHoleOp (R := R) (padArcs σ σ) hσ ≅
      oneHoleOp (R := R) (crossingArcs i' h') (isDrawable_crossingArcs i' h') :=
  oneHoleCompIso _ hσ _ (crossingArcs_pair_pad σ h₀ h₁)
    (padArcs_subst_crossingArcs_loops σ).symm

/-- Applying two functors in turn to every summand is applying their composite. -/
def mapSummandsCompIso {u v w : ℕ} (F : ShiftedDotted R u ⥤ ShiftedDotted R v)
    (G : ShiftedDotted R v ⥤ ShiftedDotted R w) [F.Additive] [G.Additive]
    (K : HomologicalComplex (Mat_ (ShiftedDotted R u)) sh) :
    (G.mapMat_.mapHomologicalComplex sh).obj ((F.mapMat_.mapHomologicalComplex sh).obj K) ≅
      ((F ⋙ G).mapMat_.mapHomologicalComplex sh).obj K :=
  HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _) (fun _ _ => Iso.refl _)
    fun _ _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- **A crossing with added strands** is the crossing of the new places. -/
theorem nonempty_padArcs_signedCrossing (hc : StepsByOne sh)
    (h₀ : σ (Sum.inl ⟨i, by omega⟩) = ⟨i', by omega⟩)
    (h₁ : σ (Sum.inl ⟨i + 1, h⟩) = ⟨i' + 1, h'⟩) (o : Bool) (s : ℤ) {p q : ℤ}
    (hpq : sh.Rel p q) :
    Nonempty (((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex sh).obj
        (signedCrossing R i h o s hpq) ≅ signedCrossing R i' h' o s hpq) := by
  obtain ⟨e⟩ := nonempty_mapped_holeEdge_iso (R := R) hc i h o s hpq
  obtain ⟨e'⟩ := nonempty_mapped_holeEdge_iso (R := R) hc i' h' o s hpq
  exact ⟨((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex sh).mapIso e.symm ≪≫
    mapSummandsCompIso _ _ _ ≪≫ mapSummandsIso (crossingPadIso R σ hσ h₀ h₁) _ ≪≫ e'⟩

end Crossing

/-! ### Crossingless tangles -/

section Diagram

variable {b c l N M : ℕ} (σ : Fin b ⊕ Fin l ≃ Fin N) (τ : Fin c ⊕ Fin l ≃ Fin M)

/-- The place of a point of a tangle among those of the tangle with added strands. -/
def padPlace : Fin b ⊕ Fin c → Fin N ⊕ Fin M := Sum.map (σ ∘ Sum.inl) (τ ∘ Sum.inl)

/-- A point of the hole goes to its place. -/
theorem padPair_hole (s : Fin b ⊕ Fin c) :
    padPair σ τ (Sum.inr ⟨0, boundaryEquiv b c s⟩) =
      Sum.inl (boundaryEquiv N M (padPlace σ τ s)) := by
  rcases s with s | s <;> simp [padPair, padPlace]

/-- **The diagram and the circles of a tangle with added strands.** -/
theorem padArcs_smoothing (hσ : (padArcs σ τ).IsDrawable) (O : Smoothing (b + c))
    (D : Diagram N M) (hold : ∀ s, D.1 (padPlace σ τ s) = padPlace σ τ (O.toDiagram.1 s))
    (hnew : ∀ t, D.1 (Sum.inl (σ (Sum.inr t))) = Sum.inr (τ (Sum.inr t))) :
    Smoothing.toDiagram (m := N) (n := M) ((padArcs σ τ).smoothing fun _ => O) = D ∧
      ((padArcs σ τ).smoothing fun _ => O).loopCount = O.loopCount := by
  set E : Fin 1 → ArcDiagram (Fin 0) (fun i => i.elim0) (b + c) := fun _ => O.toArcDiagram
  have old : ∀ s, SubstRel (padArcs σ τ) E
      (substIncl (Sum.inl (boundaryEquiv N M (padPlace σ τ s))))
      (substIncl (Sum.inl (boundaryEquiv N M (padPlace σ τ (O.toDiagram.1 s))))) := fun s =>
    ((substRel_rim_out (padPair_hole σ τ s)).symm.trans
      (substRel_arc (E := E) (0 : Fin 1) (z := Sum.inl (boundaryEquiv b c s))
        (w := Sum.inl (boundaryEquiv b c (O.toDiagram.1 s)))
        (congrArg Sum.inl ((boundaryEquiv b c).apply_symm_apply _).symm))).trans
      (substRel_rim_out (padPair_hole σ τ (O.toDiagram.1 s)))
  have hne : ∀ x, (Sum.inl (boundaryEquiv N M x) :
      ArcEnd (Σ _ : Fin 1, Fin 0) (fun y => y.2.elim0) (N + M)) ≠
        Sum.inl (boundaryEquiv N M (D.1 x)) := fun x h =>
    D.2.2.1 x ((boundaryEquiv N M).injective (Sum.inl_injective h)).symm
  have key : ∀ x, SubstRel (padArcs σ τ) E (substIncl (Sum.inl (boundaryEquiv N M x)))
      (substIncl (Sum.inl (boundaryEquiv N M (D.1 x)))) := by
    rintro (u | v)
    · obtain ⟨i | t, rfl⟩ := σ.surjective u
      · rw [show Sum.inl (σ (Sum.inl i)) = padPlace σ τ (Sum.inl i) from rfl, hold]
        exact old _
      · rw [hnew]
        exact substRel_out_out (padPair_new_bottom σ τ t)
    · obtain ⟨j | t, rfl⟩ := τ.surjective v
      · rw [show Sum.inr (τ (Sum.inl j)) = padPlace σ τ (Sum.inr j) from rfl, hold]
        exact old _
      · rw [show Sum.inr (τ (Sum.inr t)) = D.1 (Sum.inl (σ (Sum.inr t))) from (hnew t).symm,
          D.2.1, hnew]
        exact (substRel_out_out (padPair_new_bottom σ τ t)).symm
  refine ⟨Subtype.ext (funext fun x => ?_), ?_⟩
  · change (boundaryEquiv N M).symm
      (((padArcs σ τ).smoothing fun _ => O).pair (boundaryEquiv N M x)) = _
    have : IsEmpty (Σ _ : Fin 1, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
    rw [Equiv.symm_apply_eq, hσ.smoothing_pair]
    exact Sum.inl_injective (β := Σ y : Σ _ : Fin 1, Fin 0, Fin y.2.elim0)
      ((((padArcs σ τ).subst E).inl_outerPair _).trans (subst_pair_eq_of_rel (hne x) (key x)))
  · have hl : ((padArcs σ τ).subst E).loops = O.loopCount := by
      rw [subst_loops_of_rel]
      · exact (zero_add _).trans ((Fin.sum_univ_one _).trans rfl)
      · intro i p
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨s, rfl⟩ := (boundaryEquiv b c).surjective p
        exact ⟨_, substRel_rim_out (padPair_hole σ τ s)⟩
    refine Eq.trans ?_ hl
    change Fintype.card (Fin (padArcs σ τ).loops ⊕ (Σ _ : Fin 1, O.Loop) ⊕
      (padArcs σ τ).SubstLoop E) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, ← add_assoc]
    rfl

/-- **A crossingless tangle with added strands** is the tangle with these strands. -/
theorem nonempty_padArcs_ofDiagram (hσ : (padArcs σ τ).IsDrawable) (D₀ : Diagram b c)
    (D : Diagram N M) (hold : ∀ s, D.1 (padPlace σ τ s) = padPlace σ τ (D₀.1 s))
    (hnew : ∀ t, D.1 (Sum.inl (σ (Sum.inr t))) = Sum.inr (τ (Sum.inr t))) (s : ℤ) :
    Nonempty ((oneHoleOp (R := R) (padArcs σ τ) hσ).obj
        (ShiftedDotted.of R (Smoothing.ofDiagram D₀) s) ≅
      ShiftedDotted.of R (Smoothing.ofDiagram D) s) := by
  obtain ⟨h₁, h₂⟩ := padArcs_smoothing σ τ hσ (Smoothing.ofDiagram D₀) D
    (fun s => by rw [hold, Smoothing.toDiagram_ofDiagram]) hnew
  refine ⟨ShiftedDotted.isoOfDiagram _ _ (h₁.trans (Smoothing.toDiagram_ofDiagram D).symm)
    (h₂.trans ((Smoothing.loopCount_ofDiagram D₀).trans (Smoothing.loopCount_ofDiagram D).symm))
    ?_⟩
  exact Fin.sum_univ_one fun _ => s

/-- The identity with added strands is the identity. -/
theorem nonempty_padArcs_id {n N : ℕ} (σ : Fin n ⊕ Fin l ≃ Fin N)
    (hσ : (padArcs σ σ).IsDrawable) (s : ℤ) :
    Nonempty ((oneHoleOp (R := R) (padArcs σ σ) hσ).obj
        (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id n)) s) ≅
      ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) s) :=
  nonempty_padArcs_ofDiagram σ σ hσ (Diagram.id n) (Diagram.id N)
    (fun s => match s with | Sum.inl _ => rfl | Sum.inr _ => rfl) (fun _ => rfl) s

end Diagram

/-! ### Words -/

section Word

variable {n l N : ℕ} (σ : Fin n ⊕ Fin l ≃ Fin N) (hσ : (padArcs σ σ).IsDrawable)

/-- **The complex of a word with added strands** is the complex of the renumbered word. -/
theorem nonempty_padArcs_braidWordComplex (f : Fin (n - 1) → Fin (N - 1))
    (h₀ : ∀ i : Fin (n - 1), σ (Sum.inl ⟨i, by omega⟩) = ⟨f i, by omega⟩)
    (h₁ : ∀ i : Fin (n - 1), σ (Sum.inl ⟨i + 1, by omega⟩) = ⟨f i + 1, by omega⟩) :
    ∀ w, Nonempty
      (((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex _).obj
        (braidWordComplex R w) ≅ braidWordComplex R (w.map f))
  | [] => by
    obtain ⟨e⟩ := nonempty_padArcs_id (R := R) σ hσ 0
    exact ⟨((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex _).mapIso
      (diagramIsoOneSummand _) ≪≫ mapOneSummandIso _ _ _ ≪≫ oneSummandMapIso 0 e ≪≫
        (diagramIsoOneSummand _).symm⟩
  | i :: w => by
    obtain ⟨e⟩ := nonempty_padArcs_braidWordComplex f h₀ h₁ w
    obtain ⟨e₁⟩ := nonempty_padArcs_signedCrossing (R := R) σ hσ (Or.inl rfl)
      (h := by omega) (h' := by omega) (h₀ i) (h₁ i) true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    obtain ⟨e₂⟩ := nonempty_stackComplex_padArcs (R := R) hσ hσ hσ (Or.inl rfl)
      (boundedAbove_crossingComplex R (i : ℕ) (by omega)) (boundedAbove_braidWordComplex R w)
      (boundedAbove_mapMat _ (boundedAbove_crossingComplex R (i : ℕ) (by omega)))
      (boundedAbove_mapMat _ (boundedAbove_braidWordComplex R w))
    exact ⟨e₂.symm ≪≫ stackComplexMapIso (Or.inl rfl)
      (boundedAbove_mapMat _ (boundedAbove_crossingComplex R (i : ℕ) (by omega)))
      (boundedAbove_mapMat _ (boundedAbove_braidWordComplex R w))
      (boundedAbove_crossingComplex R (f i : ℕ) (by omega))
      (boundedAbove_braidWordComplex R (w.map f)) e₁ e⟩

/-- The letters of a word in range, renumbered. -/
theorem map_finWord {n N : ℕ} (g : ℕ → ℕ) (f : Fin n → Fin N) (hf : ∀ i, (f i : ℕ) = g i)
    {w : List ℕ} (hw : ∀ x ∈ w, x < n) : (finWord n w).map f = finWord N (w.map g) := by
  refine List.map_injective_iff.2 Fin.val_injective ?_
  have hg : ∀ x ∈ w.map g, x < N := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hf ⟨y, hw y hy⟩).symm.trans_lt (f ⟨y, hw y hy⟩).isLt
  rw [List.map_map, map_val_finWord hg]
  calc (finWord n w).map (Fin.val ∘ f) = (finWord n w).map (g ∘ Fin.val) :=
        List.map_congr_left fun i _ => hf i
    _ = w.map g := by rw [← List.map_map, map_val_finWord hw]

/-- **Strands added on the right of the complex of a word.** -/
theorem nonempty_padRight_braidWord (n l : ℕ) {w : List ℕ} (hw : ∀ x ∈ w, x < n - 1) :
    Nonempty (((padRight R n n l).mapMat_.mapHomologicalComplex _).obj
      (braidWordComplex R (finWord (n - 1) w)) ≅
        braidWordComplex R (finWord (n + l - 1) w)) := by
  have h := nonempty_padArcs_braidWordComplex (R := R) (finSumFinEquiv : Fin n ⊕ Fin l ≃ _)
    (isDrawable_padArcs_right n n l)
    (fun i : Fin (n - 1) => (⟨i, by omega⟩ : Fin (n + l - 1)))
    (fun _ => rfl) (fun _ => rfl) (finWord (n - 1) w)
  rwa [map_finWord id (fun i : Fin (n - 1) => (⟨i, by omega⟩ : Fin (n + l - 1))) (fun _ => rfl) hw,
    List.map_id] at h

end Word

end BarNatan

end
