import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Jacobi.SplitCopies
import Canon.Lemmas.Jacobi.SplitSum

/-!
# The parts of the Jacobi diagram of a chord diagram

A colouring of the legs of the Jacobi diagram of a chord diagram that is constant along the edges
chooses some of the chords, and its two parts are the Jacobi diagrams of the chosen chords and of
the others.  So a split sum is a sum over the sets of chords, as the coproduct is.

## Main results

* `FiniteTypeFoundations.splitSum_chordTangle`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

variable {X : Type} [DecidableEq X] (D : StrandChord.Diagram X)

/-- The colouring that gives `0` to the legs of the chords in `C` and `1` to the others. -/
def chordSetColouring (C : Finset (Sym2 (X × ℕ))) :
    (chordTangle D).V ⊕ (chordTangle D).L → Fin 2 :=
  Sum.elim (fun v => v.elim0) fun z : {z // z ∈ Raw.points D.chords} =>
    if s(z.1, (partner z).1) ∈ C then 0 else 1

/-- It is constant along the edges. -/
theorem isNodeColoring_chordSetColouring (C : Finset (Sym2 (X × ℕ))) :
    (chordTangle D).IsNodeColoring (chordSetColouring D C) := by
  rintro (⟨v, -⟩ | (z : {z // z ∈ Raw.points D.chords}))
  · exact v.elim0
  · change (if s((partner z).1, (partner (partner z)).1) ∈ C then (0 : Fin 2) else 1) =
      if s(z.1, (partner z).1) ∈ C then 0 else 1
    rw [partner_involutive D.isValid_chords z, Sym2.eq_swap]

/-- The chords coloured `0`. -/
def colouredChords (c : (chordTangle D).V ⊕ (chordTangle D).L → Fin 2) :
    Finset (Sym2 (X × ℕ)) :=
  (Finset.univ.filter fun z : {z // z ∈ Raw.points D.chords} => c (Sum.inr z) = 0).image
    fun z => s(z.1, (partner z).1)

/-- Every colouring constant along the edges comes from a set of chords. -/
theorem chordSetColouring_colouredChords (c : (chordTangle D).V ⊕ (chordTangle D).L → Fin 2)
    (hc : (chordTangle D).IsNodeColoring c) :
    chordSetColouring D (colouredChords D c) = c := by
  funext a
  rcases a with v | (z : {z // z ∈ Raw.points D.chords})
  · exact v.elim0
  · change (if s(z.1, (partner z).1) ∈ colouredChords D c then (0 : Fin 2) else 1) = c (Sum.inr z)
    have hmem : s(z.1, (partner z).1) ∈ colouredChords D c ↔ c (Sum.inr z) = 0 := by
      simp only [colouredChords, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨w, hw, he⟩ => ?_, fun h => ⟨z, h, rfl⟩⟩
      rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨-, h⟩
      · rwa [← Subtype.ext h]
      · rw [← Subtype.ext h]
        exact (hc (Sum.inr w)).trans hw
    rcases h0 : c (Sum.inr z) with ⟨_ | _ | n, hn⟩
    · exact if_pos (hmem.mpr h0)
    · exact if_neg fun h => absurd ((hmem.mp h).symm.trans h0) (by simp)
    · omega

/-- Every set of chords comes back from its colouring. -/
theorem colouredChords_chordSetColouring {C : Finset (Sym2 (X × ℕ))} (hC : C ⊆ D.chords) :
    colouredChords D (chordSetColouring D C) = C := by
  ext e
  refine Finset.mem_image.trans ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' : (if s(z.1, (partner z).1) ∈ C then (0 : Fin 2) else 1) = 0 :=
      (Finset.mem_filter.mp hz).2
    by_contra h
    rw [if_neg h] at hz'
    exact absurd hz' (by decide)
  · intro he
    induction e using Sym2.ind with
    | _ P Q =>
      refine ⟨⟨P, Raw.mem_points.mpr ⟨_, hC he, Sym2.mem_mk_left P Q⟩⟩, ?_⟩
      have hQ := partner_eq (T := D.chords) D.isValid_chords
        (z := ⟨P, Raw.mem_points.mpr ⟨_, hC he, Sym2.mem_mk_left P Q⟩⟩)
        (w := ⟨Q, Raw.mem_points.mpr ⟨_, hC he, Sym2.mem_mk_right P Q⟩⟩) (hC he)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hQ]⟩
      change (if s(P, (partner (_ : {z // z ∈ Raw.points D.chords})).1) ∈ C then (0 : Fin 2) else 1) = 0
      rw [hQ]
      exact if_pos he

variable {R : Type*} [CommRing R] {κ : X → SiteKind}

/-- A part is the Jacobi diagram of its chords. -/
theorem of_part_chordSetColouring {C : Finset (Sym2 (X × ℕ))} (i : Fin 2)
    (T : Finset (Sym2 (X × ℕ))) (hT : T ⊆ D.chords)
    (hi : ∀ e ∈ D.chords, (if e ∈ C then (0 : Fin 2) else 1) = i ↔ e ∈ T) :
    TangleSpace.of R κ ((chordTangle D).part (chordSetColouring D C)
        (isNodeColoring_chordSetColouring D C) i) =
      TangleSpace.of R κ (chordTangle (Diagram.ofRaw T)) := by
  set P : (chordTangle D).V ⊕ (chordTangle D).L → Prop := fun a => chordSetColouring D C a = i
    with hP
  let L' := {z : {z // z ∈ Raw.points D.chords} // P (Sum.inr z)}
  have hpart : ∀ z : L', P (Sum.inr (partner z.1)) := fun z =>
    (isNodeColoring_chordSetColouring D C (Sum.inr z.1)).trans z.2
  let τ : L' → L' := fun z => ⟨partner z.1, hpart z⟩
  have hτ : Function.Involutive τ := fun z =>
    Subtype.ext (partner_involutive D.isValid_chords z.1)
  have hτ' : ∀ z, τ z ≠ z := fun z h => partner_ne D.isValid_chords z.1 (congrArg Subtype.val h)
  let key : L' → X × ℕ := fun z => z.1.1
  have hkey : Function.Injective key := fun a b h => Subtype.ext (Subtype.ext h)
  have hTv : Raw.IsValid T := ⟨fun e he => D.isValid_chords.1 e (hT he),
    fun e he e' he' h => D.isValid_chords.2 e (hT he) e' (hT he') h⟩
  let f : {v : Fin 0 // P (Sum.inl v)} ≃ Fin 0 :=
    @Equiv.equivOfIsEmpty _ _ ⟨fun v => v.1.elim0⟩ _
  refine (TangleSpace.of_iso ((TangleDiagram.Iso.of_pair
    (D := (chordTangle D).part (chordSetColouring D C) (isNodeColoring_chordSetColouring D C) i)
    (E := placedTangle key τ hτ hτ') f (Equiv.refl L') ?_ ?_).trans
      (chordTangle_ofRaw_iso hτ hτ' hkey hTv ?_ ?_ κ))).symm
  · rintro (⟨⟨v, -⟩, -⟩ | z)
    · exact v.elim0
    · have e := (chordTangle D).partIncl_restrictGraph_pair P
        ((isNodeColoring_chordSetColouring D C).isPart i) (Sum.inr z)
      rcases hp : ((chordTangle D).restrictGraph P
          ((isNodeColoring_chordSetColouring D C).isPart i)).pair (Sum.inr z) with
        ⟨⟨v, -⟩, -⟩ | w
      · exact v.elim0
      · rw [hp] at e
        have hw : w = τ z := Subtype.ext (Sum.inr.inj e)
        have hp' : ((chordTangle D).part (chordSetColouring D C)
            (isNodeColoring_chordSetColouring D C) i).graph.pair (Sum.inr z) = Sum.inr w := hp
        rw [hp', hw]
        rfl
  · intro x
    refine SiteKind.SameLegs.of_eq _ ?_
    refine (eq_of_increasing (pairwise_sortByHeight hkey x) ?_ fun z => ?_).trans
      (List.map_id _).symm
    · exact (pairwise_sortByHeight Subtype.val_injective x).filterMap _ fun a b hab a' ha b' hb => by
        have hval : ∀ {u : {z // z ∈ Raw.points D.chords}} {u' : L'},
            (if h : P (Sum.inr u) then some (⟨u, h⟩ : L') else none) = some u' → u'.1 = u :=
          fun {u u'} e => by
          by_cases h : P (Sum.inr u)
          · rw [dif_pos h] at e
            exact (congrArg Subtype.val (Option.some.inj e)).symm
          · rw [dif_neg h] at e
            cases e
        change a'.1.1.2 < b'.1.1.2
        rw [hval ha, hval hb]
        exact hab
    · exact (mem_sortByHeight key).trans (((chordTangle D).mem_legs_restrict P
        ((isNodeColoring_chordSetColouring D C).isPart i) x z).trans
          (mem_sortByHeight _)).symm
  · intro z
    exact (hi _ (mk_partner_mem z.1)).mp z.2
  · intro w hw
    obtain ⟨e, he, hwe⟩ := Raw.mem_points.mp hw
    let z : {z // z ∈ Raw.points D.chords} := ⟨w, Raw.mem_points.mpr ⟨e, hT he, hwe⟩⟩
    refine ⟨⟨z, ?_⟩, rfl⟩
    have he' : s(z.1, (partner z).1) = e :=
      D.isValid_chords.eq_of_mem (mk_partner_mem z) (hT he) (Sym2.mem_mk_left _ _) hwe
    exact (hi _ (mk_partner_mem z)).mpr (he' ▸ he)

/-- **A split sum of a chord diagram is the sum over its sets of chords.** -/
theorem splitSum_chordTangle {M : Type*} [AddCommGroup M] [Module R M]
    (β : TangleSpace R κ →ₗ[R] TangleSpace R κ →ₗ[R] M) :
    TangleDiagram.splitSum β (chordTangle D) =
      ∑ C ∈ D.chords.powerset, β (TangleSpace.of R κ (chordTangle (Diagram.ofRaw C)))
        (TangleSpace.of R κ (chordTangle (Diagram.ofRaw (D.chords \ C)))) := by
  rw [TangleDiagram.splitSum, ← Finset.sum_filter_of_ne (p := (chordTangle D).IsNodeColoring)
    fun c _ h => by by_contra hc; rw [dif_neg hc] at h; exact h rfl]
  refine Finset.sum_bij' (fun c _ => colouredChords D c) (fun C _ => chordSetColouring D C)
    (fun c _ => Finset.mem_powerset.mpr fun e he => ?_)
    (fun C _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNodeColoring_chordSetColouring D C⟩)
    (fun c hc => chordSetColouring_colouredChords D c (Finset.mem_filter.mp hc).2)
    (fun C hC => colouredChords_chordSetColouring D (Finset.mem_powerset.mp hC)) (fun c hc => ?_)
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp he
    exact mk_partner_mem z
  · have hn := (Finset.mem_filter.mp hc).2
    rw [dif_pos hn]
    obtain ⟨C, hC, rfl⟩ : ∃ C, C ⊆ D.chords ∧ chordSetColouring D C = c :=
      ⟨colouredChords D c, fun e he => by
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp he
        exact mk_partner_mem z, chordSetColouring_colouredChords D c hn⟩
    rw [colouredChords_chordSetColouring D hC,
      of_part_chordSetColouring D 0 C hC fun e _ => by
        split_ifs with h <;> simp [h],
      of_part_chordSetColouring D 1 (D.chords \ C) Finset.sdiff_subset fun e he => by
        split_ifs with h <;> simp [h, he]]

end FiniteTypeFoundations

end
