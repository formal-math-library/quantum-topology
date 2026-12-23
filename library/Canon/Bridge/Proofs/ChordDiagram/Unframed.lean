import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.ChordDiagram.Product
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Other.Proofs.FiniteType.ConnectSumAt

/-!
# Unframed chord diagrams and connected sums in the two parts of the library

The identification of the chord diagrams on circles passes to the quotients by the one-term
relations and carries the connected sum at a component to the connected sum along that circle.

## Main results

* `ChordDiagram.Space.ofFramed_classOf`: the class of a word in any names of chords.
* `ChordDiagram.Space.ofUnframed`: the map on unframed diagrams.
* `ChordDiagram.Space.ofFramed_connectSumAt`, `ChordDiagram.Space.ofUnframed_connectSumAt`: the
  maps respect connected sums.
-/

noncomputable section

open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSpace)

namespace ChordDiagram

attribute [local instance 2000] instBEqOfDecidableEq

variable {k d : ℕ}

/-- A diagram with an isolated chord in the other part of the library has one in this library. -/
theorem OnCircles.hasIsolatedChord_ofOther
    {D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d} (h : D.HasIsolatedChord) :
    (OnCircles.ofOther D).HasIsolatedChord := by
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  obtain ⟨a, c, u, q, s, hc, hq⟩ := Canon.FiniteType.ChordDiagram.hasIsolatedChord_mk.1 h
  rcases c with c | c
  swap
  · exact c.elim0
  rw [OnCircles.ofOther_mk]
  refine OnCircles.hasIsolatedChord_mk_of_isRotated (c := c) (a := (a : ℕ))
    (s := q.map Fin.val) (v := s.map Fin.val ++ u.map Fin.val) _ ?_ ?_
  · refine (List.IsRotated.map hc Fin.val).trans ?_
    simpa using List.isRotated_append (l := u.map Fin.val)
      (l' := (a : ℕ) :: (q.map Fin.val ++ (a : ℕ) :: s.map Fin.val))
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    rw [List.count_map_of_injective _ _ Fin.val_injective, hq b hb]

namespace Space

variable (R : Type*) [CommRing R] (k d)

/-- The class of a chord word in any names of chords, renamed injectively by natural numbers. -/
theorem ofFramed_classOf {α : Type*} [DecidableEq α] [Fintype α]
    {W : (Skeleton.circles k).Component → List α} (hcard : Fintype.card α = d)
    (hW : ∀ a, ∑ c, (W c).count a = 2) {f : α → ℕ} (hf : Function.Injective f) :
    ofFramed k d R (Canon.FiniteType.ChordWord.classOf R d W) =
      Space.ofWords R (fun c => (W (Sum.inl c)).map f) := by
  have hcode : IsCode fun c => (W (Sum.inl c)).map f := by
    intro c x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [← hW a, sum_circles]
    exact Finset.sum_congr rfl fun c _ => List.count_map_of_injective _ _ hf a
  rw [Space.ofWords_of_isCode R hcode, Canon.FiniteType.ChordWord.classOf,
    dif_pos ⟨hcard, hW⟩, ofFramed_ofDiagram, Canon.FiniteType.ChordWord.diagram]
  refine congrArg _ (OnCircles.ofOther_mk_eq hcode _
    (fun a => f ((Fintype.equivFinOfCardEq hcard).symm a))
    (hf.comp (Equiv.injective _)) fun c => ?_)
  simp [List.map_map, Function.comp_def]

/-- The classes of the diagrams of the other part of the library satisfy the four-term relations in the
unframed chord diagrams. -/
theorem satisfiesFourTerm_reduced_ofOther :
    Canon.FiniteType.SatisfiesFourTerm fun D =>
      ReducedSpace.of R (OnCircles.ofOther (k := k) (d := d) D) := by
  intro T
  simpa only [map_sum, map_sub, Space.toReduced_of, map_zero] using
    congrArg (Space.toReduced R k) (satisfiesFourTerm_ofOther k d R T)

/-- The class of an unframed diagram of the other part of the library, in the unframed chord diagrams. -/
def ofUnframed : ChordSpace R (Skeleton.circles k) d →ₗ[R] ReducedSpace R k :=
  ChordSpace.lift _ (satisfiesFourTerm_reduced_ofOther k d R)
    fun _ hD => ReducedSpace.of_eq_zero_of_hasIsolatedChord R (OnCircles.hasIsolatedChord_ofOther hD)

@[simp]
theorem ofUnframed_ofDiagram (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    ofUnframed k d R (ChordSpace.ofDiagram R D) = ReducedSpace.of R (OnCircles.ofOther D) :=
  ChordSpace.lift_ofDiagram _ _ _ D

/-- Forgetting the framing commutes with the identification. -/
theorem ofUnframed_ofFramed (x : FramedChordSpace R (Skeleton.circles k) d) :
    ofUnframed k d R (ChordSpace.ofFramed R x) = Space.toReduced R k (ofFramed k d R x) := by
  refine LinearMap.congr_fun (f := ofUnframed k d R ∘ₗ ChordSpace.ofFramed R)
    (g := Space.toReduced R k ∘ₗ ofFramed k d R) (FramedChordSpace.linearMap_ext fun D => ?_) x
  simp [Space.toReduced_of]

/-- The images of framed diagrams with `d` chords have degree `d`. -/
theorem ofFramed_mem_degree (x : FramedChordSpace R (Skeleton.circles k) d) :
    ofFramed k d R x ∈ Space.degree R k d :=
  (range_ofFramed k d R).le ⟨x, rfl⟩

/-- The images of unframed diagrams with `d` chords have degree `d`. -/
theorem ofUnframed_mem_degree (x : ChordSpace R (Skeleton.circles k) d) :
    ofUnframed k d R x ∈ ReducedSpace.degree R k d := by
  obtain ⟨y, rfl⟩ := ChordSpace.ofFramed_surjective R x
  rw [ofUnframed_ofFramed, ReducedSpace.degree_eq_map]
  exact Submodule.mem_map_of_mem (ofFramed_mem_degree k d R y)

variable {k d}

/-- The connected sum at a component is the connected sum along that circle. -/
theorem ofFramed_connectSumAt (c : Fin k) {i j : ℕ} (hn : i + j = d)
    (a : FramedChordSpace R (Skeleton.circles k) i) (b : FramedChordSpace R Skeleton.circle j) :
    ofFramed k d R (FramedChordSpace.connectSumAt (Sum.inl c) hn a b) =
      Space.connectedSum c (ofFramed 1 j R b) (ofFramed k i R a) := by
  induction a using FramedChordSpace.induction_on with
  | diagram D =>
    induction b using FramedChordSpace.induction_on with
    | diagram E =>
      obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective E
      have hW : ∀ x, ∑ e, (ChordWord.spliceWord (Sum.inl c) w.word
          (v.word (Sum.inl 0)) e).count x = 2 := by
        rintro (x | x)
        · rw [ChordWord.count_spliceWord_inl, w.count_eq_two]
        · rw [ChordWord.count_spliceWord_inr]
          simpa using v.count_eq_two x
      have hf : Function.Injective
          (Sum.elim (fun a : Fin i => 2 * (a : ℕ)) (fun b : Fin j => 2 * (b : ℕ) + 1)) := by
        rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega))
      rw [FramedChordSpace.connectSumAt_mk, ofFramed_classOf k d R (by simpa using hn) hW hf,
        ofFramed_ofDiagram, ofFramed_ofDiagram, OnCircles.ofOther_mk, OnCircles.ofOther_mk,
        Space.connectedSum_of_mk c (isCode_otherWords v) (isCode_otherWords w)]
      refine (Space.ofWords_of_isRotated R fun e => ?_).symm
      by_cases he : e = c
      · subst he
        rw [sumWords_self]
        simpa [ChordWord.spliceWord, otherWords, List.map_map, Function.comp_def] using
          List.isRotated_append (l := (w.word (Sum.inl e)).map fun a : Fin i => 2 * (a : ℕ))
            (l' := (v.word (Sum.inl 0)).map fun b : Fin j => 2 * (b : ℕ) + 1)
      · rw [sumWords_of_ne _ _ _ he]
        simpa [ChordWord.spliceWord, otherWords, List.map_map, Function.comp_def, he] using
          List.IsRotated.refl _
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- The unframed connected sum at a component is the connected sum along that circle. -/
theorem ofUnframed_connectSumAt (c : Fin k) {i j : ℕ} (hn : i + j = d)
    (a : ChordSpace R (Skeleton.circles k) i) (b : ChordSpace R Skeleton.circle j) :
    ofUnframed k d R (ChordSpace.connectSumAt (Sum.inl c) hn a b) =
      ReducedSpace.connectedSum c (ofUnframed 1 j R b) (ofUnframed k i R a) := by
  obtain ⟨a, rfl⟩ := ChordSpace.ofFramed_surjective R a
  obtain ⟨b, rfl⟩ := ChordSpace.ofFramed_surjective R b
  have hb : ofUnframed 1 j R (ChordSpace.ofFramed R b) = Space.toReduced R 1 (ofFramed 1 j R b) :=
    ofUnframed_ofFramed 1 j R b
  rw [ChordSpace.connectSumAt_ofFramed, hb, ofUnframed_ofFramed, ofUnframed_ofFramed,
    ofFramed_connectSumAt, Space.toReduced_connectedSum]

end Space

end ChordDiagram

end
