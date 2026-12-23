/-
Boxes among straight strands, and turned boxes among them.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedBox

/-!
# Boxes among straight strands

A complex among straight strands is that complex on its band, whatever the names of the other
strands, and a turned one is the turned complex on the band.

## Main results

* `BarNatan.padArcs_pair_padArcs`: straight strands added in two steps.
* `BarNatan.mk_placedComplex`, `BarNatan.mk_placedComplex_turn`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram

attribute [local instance] additive_mapMat

section Arcs

variable {n l l' N N' : ℕ}

variable (σ : Fin n ⊕ Fin l ≃ Fin N) (σ' : Fin N ⊕ Fin l' ≃ Fin N') {l'' : ℕ}
  (σ'' : Fin n ⊕ Fin l'' ≃ Fin N') (h : ∀ i, σ'' (Sum.inl i) = σ' (Sum.inl (σ (Sum.inl i))))

include h in
/-- Straight strands added in two steps. -/
theorem padArcs_pair_padArcs : ∀ x, (padArcs σ'' σ'').pair (oneJoin x) =
    oneJoin (((padArcs σ' σ').subst fun _ => padArcs σ σ).pair x) := by
  refine joinEnd_pair_of_rel (D := padArcs σ' σ') (E := fun _ => padArcs σ σ) fun x => ?_
  have oldBot : ∀ i, SubstRel (padArcs σ' σ') (fun _ : Fin 1 => padArcs σ σ)
      (substIncl (Sum.inl (boundaryEquiv N' N' (Sum.inl (σ'' (Sum.inl i))))))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv n n (Sum.inl i)⟩)) := fun i => by
    rw [h]
    exact (substRel_rim_out (padPair_hole_bottom σ' σ' _)).symm.trans
      (substRel_arc (E := fun _ => padArcs σ σ) (0 : Fin 1) (padPair_old_bottom σ σ i))
  have oldTop : ∀ i, SubstRel (padArcs σ' σ') (fun _ : Fin 1 => padArcs σ σ)
      (substIncl (Sum.inl (boundaryEquiv N' N' (Sum.inr (σ'' (Sum.inl i))))))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv n n (Sum.inr i)⟩)) := fun i => by
    rw [h]
    exact (substRel_rim_out (padPair_hole_top σ' σ' _)).symm.trans
      (substRel_arc (E := fun _ => padArcs σ σ) (0 : Fin 1) (padPair_old_top σ σ i))
  have new : ∀ t, SubstRel (padArcs σ' σ') (fun _ : Fin 1 => padArcs σ σ)
      (substIncl (Sum.inl (boundaryEquiv N' N' (Sum.inl (σ'' (Sum.inr t))))))
      (substIncl (Sum.inl (boundaryEquiv N' N' (Sum.inr (σ'' (Sum.inr t)))))) := fun t => by
    obtain ⟨v | u, hu⟩ := σ'.surjective (σ'' (Sum.inr t))
    · obtain ⟨i | u, rfl⟩ := σ.surjective v
      · exact absurd (σ''.injective ((hu.symm.trans (h i).symm))) Sum.inr_ne_inl
      · rw [← hu]
        exact ((substRel_rim_out (padPair_hole_bottom σ' σ' _)).symm.trans
          (substRel_arc (E := fun _ => padArcs σ σ) (0 : Fin 1) (padPair_new_bottom σ σ u))).trans
            (substRel_rim_out (padPair_hole_top σ' σ' _))
    · rw [← hu]
      exact substRel_out_out (padPair_new_bottom σ' σ' u)
  rcases x with q | ⟨⟨i₀, j₀⟩, p⟩
  · obtain ⟨s | s, rfl⟩ := (boundaryEquiv N' N').surjective q <;>
      obtain ⟨i | t, rfl⟩ := σ''.surjective s
    · exact ⟨_, _, Or.inl rfl, oldBot i, padPair_old_bottom σ'' σ'' i⟩
    · exact ⟨_, _, Or.inl rfl, new t, padPair_new_bottom σ'' σ'' t⟩
    · exact ⟨_, _, Or.inl rfl, oldTop i, padPair_old_top σ'' σ'' i⟩
    · exact ⟨_, _, Or.inr rfl, new t, padPair_new_bottom σ'' σ'' t⟩
  · obtain rfl : i₀ = 0 := Subsingleton.elim _ _
    obtain rfl : j₀ = 0 := Subsingleton.elim _ _
    obtain ⟨i | i, rfl⟩ := (boundaryEquiv n n).surjective p
    · exact ⟨_, _, Or.inr rfl, oldBot i, padPair_old_bottom σ'' σ'' i⟩
    · exact ⟨_, _, Or.inr rfl, oldTop i, padPair_old_top σ'' σ'' i⟩

/-- Straight strands added in two steps close no curve. -/
theorem padArcs_subst_padArcs_loops :
    ((padArcs σ' σ').subst fun _ => padArcs σ σ).loops = 0 := by
  rw [subst_loops_of_rel]
  · exact (zero_add _).trans (Finset.sum_eq_zero fun _ _ => rfl)
  · intro k p
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain ⟨s | s, rfl⟩ := (boundaryEquiv N N).surjective p
    · exact ⟨_, substRel_rim_out (padPair_hole_bottom σ' σ' s)⟩
    · exact ⟨_, substRel_rim_out (padPair_hole_top σ' σ' s)⟩

/-- Turning the hole of a diagram is placing the turned radial diagram into it. -/
theorem turnHole_pair_radial {m k : ℕ} (P : ArcDiagram (Fin 1) (fun _ => m + m) k) :
    ∀ x, (turnHole P).pair (oneJoin x) =
      oneJoin ((P.subst fun _ => turnHole (radial (m + m))).pair x) := by
  refine joinEnd_pair_of_rel (D := P) (E := fun _ => turnHole (radial (m + m))) fun x => ?_
  have seam : ∀ p, SubstRel P (fun _ : Fin 1 => turnHole (radial (m + m)))
      (Sum.inr ⟨0, Sum.inl p⟩) (substIncl (Sum.inr ⟨⟨0, 0⟩, finAddFlip p⟩)) := fun p =>
    substRel_arc (E := fun _ => turnHole (radial (m + m))) (0 : Fin 1) rfl
  rcases x with q | ⟨⟨i₀, j₀⟩, p⟩
  · rcases hq : P.pair (Sum.inl q) with q' | ⟨i, p⟩
    · refine ⟨_, Sum.inl q', Or.inl rfl, substRel_out_out hq, ?_⟩
      simp [joinEnd, turnHole, turnHoleEnd, hq]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨_, Sum.inr ⟨⟨0, 0⟩, finAddFlip p⟩, Or.inl rfl,
        (substRel_rim_out (by rw [← hq, P.pair_pair])).symm.trans (seam p), ?_⟩
      simp [joinEnd, turnHole, turnHoleEnd, hq, oneSlot]
  · obtain rfl : i₀ = 0 := Subsingleton.elim _ _
    obtain rfl : j₀ = 0 := Subsingleton.elim _ _
    obtain ⟨u, rfl⟩ := (finAddFlip (m := m) (n := m)).surjective p
    rcases hq : P.pair (Sum.inr ⟨0, u⟩) with q' | ⟨i, v⟩
    · refine ⟨_, Sum.inl q', Or.inl rfl, (seam u).symm.trans (substRel_rim_out hq), ?_⟩
      simp [joinEnd, turnHole, turnHoleEnd, hq, oneSlot]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨_, Sum.inr ⟨⟨0, 0⟩, finAddFlip v⟩, Or.inl rfl,
        (seam u).symm.trans ((substRel_rim_rim hq).trans (seam v)), ?_⟩
      simp [joinEnd, turnHole, turnHoleEnd, hq, oneSlot]

/-- Turning the hole closes no new curve when the hole is joined to the boundary only. -/
theorem turnHole_subst_radial_loops {m k : ℕ} (P : ArcDiagram (Fin 1) (fun _ => m + m) k) :
    (turnHole P).loops = (P.subst fun _ => turnHole (radial (m + m))).loops := by
  rw [subst_loops_of_rel]
  · exact ((congrArg (P.loops + ·) (Finset.sum_eq_zero fun _ _ => rfl)).trans (add_zero _)).symm
  · intro i p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨Sum.inr ⟨⟨0, 0⟩, finAddFlip p⟩,
      substRel_arc (E := fun _ => turnHole (radial (m + m))) (0 : Fin 1) rfl⟩

end Arcs

section Boxes

variable {R : Type} [CommRing R] {N m o l : ℕ}

/-- A complex among straight strands. -/
def placedComplex {n : ℕ} (P : ArcDiagram (Fin 1) (fun _ => n + n) (N + N)) (hP : P.IsDrawable)
    (C : BddTangleComplex R n) : BddTangleComplex R N :=
  ⟨((oneHoleOp (R := R) P hP).mapMat_.mapHomologicalComplex _).obj C.1, boundedAbove_mapMat _ C.2⟩

/-- The split of the places into a band and the rest. -/
def bandSplit (o m l' : ℕ) : Fin m ⊕ Fin (o + l') ≃ Fin (o + m + l') :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    (Equiv.sumAssoc _ _ _).symm).trans
      ((Equiv.sumCongr (leftSplit o m) (Equiv.refl _)).trans finSumFinEquiv)

/-- The place of a strand of the band. -/
theorem bandSplit_inl (o m l' : ℕ) (i : Fin m) : (bandSplit o m l' (Sum.inl i) : ℕ) = o + i := by
  simp [bandSplit, leftSplit_inl]

/-- A band among straight strands can be drawn. -/
theorem isDrawable_padArcs_bandSplit (o m l' : ℕ) :
    (padArcs (bandSplit o m l') (bandSplit o m l')).IsDrawable :=
  IsDrawable.of_joinEnd (isDrawable_padArcs_right (o + m) (o + m) l')
    (fun _ => isDrawable_padArcs_left o m m) oneSlot (fun _ => rfl) _
    (padArcs_pair_padArcs (leftSplit o m) finSumFinEquiv (bandSplit o m l') fun _ => rfl)
    (padArcs_subst_padArcs_loops _ _).symm

/-- **A complex among straight strands is the complex on its band.** -/
theorem mk_placedComplex {l' : ℕ} {σ : Fin m ⊕ Fin l ≃ Fin N} (h : o + m + l' = N)
    (hσ : ∀ i, (σ (Sum.inl i) : ℕ) = o + i) (hd : (padArcs σ σ).IsDrawable)
    (C : BddTangleComplex R m) :
    StackClass.mk (placedComplex (padArcs σ σ) hd C) = StackClass.boxAt h C := by
  subst h
  refine StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso ?_⟩
  refine (mapSummandsCompIso (oneHoleOp _ (isDrawable_padArcs_left o m m))
    (oneHoleOp _ (isDrawable_padArcs_right (o + m) (o + m) l')) C.1 ≪≫
      mapSummandsIso (oneHoleCompIso (isDrawable_padArcs_left o m m)
        (isDrawable_padArcs_right (o + m) (o + m) l') hd (fun x => ?_) ?_) C.1).symm
  · exact padArcs_pair_padArcs (leftSplit o m) finSumFinEquiv σ
      (fun i => Fin.ext ((hσ i).trans (by simp [leftSplit_inl]))) x
  · exact (padArcs_subst_padArcs_loops _ _).symm

/-- **A turned complex among straight strands is the turned complex on its band.** -/
theorem mk_placedComplex_turn {l' : ℕ} {σ : Fin m ⊕ Fin l ≃ Fin N} (h : o + m + l' = N)
    (hσ : ∀ i, (σ (Sum.inl i) : ℕ) = o + i) (hd : (padArcs σ σ).IsDrawable)
    (C : BddTangleComplex R m) :
    StackClass.mk (placedComplex (turnHole (padArcs σ σ)) (isDrawable_turnHole hd) C) =
      StackClass.boxAt h C.turn := by
  rw [← mk_placedComplex h hσ hd]
  refine StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso ?_⟩
  exact (mapSummandsCompIso (turnFunctor R m) (oneHoleOp _ hd) C.1 ≪≫
    mapSummandsIso (oneHoleCompIso (isDrawable_turnHole (isDrawable_radial _)) hd
      (isDrawable_turnHole hd) (turnHole_pair_radial _) (turnHole_subst_radial_loops _)) C.1).symm

/-- Projectors up to homotopy equivalence are homotopy equivalent. -/
theorem BddTangleComplex.IsProjectorLike.nonempty_homotopyEquiv {C C' : BddTangleComplex R m}
    (hC : C.IsProjectorLike) (hC' : C'.IsProjectorLike) :
    Nonempty (HomotopyEquiv C.1 C'.1) := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := hC
  obtain ⟨Q', hQ', ⟨e'⟩⟩ := hC'
  obtain ⟨u⟩ := hQ.nonempty_homotopyEquiv hQ'
  exact ⟨e.trans (u.trans e'.symm)⟩

end Boxes

end BarNatan
