/-
Projectors on bands of strands.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BandAbsorption
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCrossings
import Canon.TemperleyLieb.Compose

/-!
# Boxes on bands

The places of `N` strands are cut into bands of `m`.  A box on the band `k` has one summand
without turnback in the band, the unshifted identity in degree `0`, has all strands outside the
band straight and is killed by caps in the band.  A projector is a box on the only band of `m`
strands and stays a box when bands are added on either side.

## Main results

* `BarNatan.IsBandBox.ofProjector`, `BarNatan.IsBandBox.padRight`, `BarNatan.IsBandBox.padLeft`.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {N : ℕ}

/-- A box on the band of the places `o, …, o + m - 1`. -/
structure IsBandBox (m o : ℕ) (A : BddTangleComplex R N) : Prop where
  /-- The complex is zero in positive degrees. -/
  isZero_of_pos : ∀ p, 0 < p → IsZero (A.1.X p)
  /-- The summand without turnback is the unshifted identity in degree `0`, all others turn back
  at the bottom of the band. -/
  exists_identity : ∃ z : (A.1.X 0).ι, ((A.1.X 0).X z).shift = 0 ∧
    IsIdentityTangle ((A.1.X 0).X z) ∧ ∀ y : Σ p, (A.1.X p).ι, y ≠ ⟨0, z⟩ →
      ∃ (i : ℕ) (hi : i + 1 < N), o ≤ i ∧ i + 1 < o + m ∧
        ((A.1.X y.1).X y.2).smoothing.toDiagram.1 (Sum.inl ⟨i, by omega⟩) =
          Sum.inl ⟨i + 1, hi⟩
  /-- The strands outside the band are straight. -/
  straight : ∀ y : Σ p, (A.1.X p).ι, ∀ u : Fin N, ((u : ℕ) < o ∨ o + m ≤ u) →
    ((A.1.X y.1).X y.2).smoothing.toDiagram.1 (Sum.inl u) = Sum.inr u
  /-- Caps in the band kill the complex. -/
  killed : ∀ i, o ≤ i → i + 1 < o + m → A.KilledAt i

namespace BddTangleComplex

/-- A complex killed by caps however the number of their top points is named. -/
theorem killedAt_of_capTo {X : BddTangleComplex R N} {M i : ℕ} (h : N - 2 = M) (hi : i + 1 < N)
    (hX : IsContractibleComplex (stackComplex (Or.inl rfl) (capToComplex R h i hi 0 0) X.1
      (boundedAbove_oneSummand 0 _) X.2)) : X.KilledAt i := by
  subst h
  obtain ⟨H⟩ := hX
  exact ⟨hi, ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv (HomotopyEquiv.ofIso
    (stackComplexMapIso (Or.inl rfl) (boundedAbove_oneSummand 0 _) X.2
      (boundedAbove_diagramComplex R _ _) X.2 (diagramIsoOneSummand _).symm
      (Iso.refl _)))).nonempty_homotopy⟩

/-- The cap that kills a complex, as a complex of one summand. -/
theorem KilledAt.capTo {X : BddTangleComplex R N} {i : ℕ} (hX : X.KilledAt i) (hi : i + 1 < N) :
    IsContractibleComplex (stackComplex (Or.inl rfl) (capToComplex R rfl i hi 0 0) X.1
      (boundedAbove_oneSummand 0 _) X.2) := by
  obtain ⟨_, ⟨H⟩⟩ := hX
  exact ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv (HomotopyEquiv.ofIso
    (stackComplexMapIso (Or.inl rfl) (boundedAbove_diagramComplex R _ _) X.2
      (boundedAbove_oneSummand 0 _) X.2 (diagramIsoOneSummand _)
      (Iso.refl _)))).nonempty_homotopy

end BddTangleComplex

/-- A projector is a box on the band of all strands. -/
theorem IsBandBox.ofProjector {C : CochainComplex (Mat_ (ShiftedDotted R (N + N))) ℤ}
    (hC : IsCategorifiedProjector (Or.inl rfl) C) :
    IsBandBox N 0 (⟨C, hC.boundedAbove⟩ : BddTangleComplex R N) where
  isZero_of_pos := hC.isZero_of_pos
  exists_identity := by
    obtain ⟨z, hs, hz, hy⟩ := hC.exists_identity_zero
    refine ⟨z, hs, hz, fun y hne => ?_⟩
    obtain ⟨a, b, hab⟩ := (hy y hne).both.1
    obtain ⟨i, hi, h⟩ := (((C.X y.1).X y.2).smoothing.toDiagram).2.exists_inl_succ hab
    exact ⟨i, hi, Nat.zero_le _, by omega, h⟩
  straight y u h := absurd u.isLt (by omega)
  killed i _ h := ⟨by omega, hC.cap_contractible i (by omega)⟩

variable (l : ℕ)

/-- Adding strands on the right. -/
def BddTangleComplex.padRight (A : BddTangleComplex R N) : BddTangleComplex R (N + l) :=
  ⟨((BarNatan.padRight R N N l).mapMat_.mapHomologicalComplex _).obj A.1,
    boundedAbove_mapMat _ A.2⟩

/-- Adding strands on the left. -/
def BddTangleComplex.padLeft (A : BddTangleComplex R N) : BddTangleComplex R (l + N) :=
  ⟨((BarNatan.padLeft R l N N).mapMat_.mapHomologicalComplex _).obj A.1,
    boundedAbove_mapMat _ A.2⟩

/-- The diagram of a smoothing with strands added on the right. -/
theorem padRight_toDiagram (X : ShiftedDotted R (N + N)) :
    ((BarNatan.padRight R N N l).obj X).smoothing.toDiagram =
        X.smoothing.toDiagram.tensor (Diagram.id l) ∧
      ((BarNatan.padRight R N N l).obj X).smoothing.loopCount = X.smoothing.loopCount ∧
      ((BarNatan.padRight R N N l).obj X).shift = X.shift := by
  obtain ⟨h₁, h₂⟩ := padArcs_smoothing finSumFinEquiv finSumFinEquiv
    (isDrawable_padArcs_right N N l) X.smoothing (X.smoothing.toDiagram.tensor (Diagram.id l))
    (fun s => by
      have := TemperleyLiebB.tensorPartner_apply X.smoothing.toDiagram.1
        (TemperleyLiebB.idPartner l) (Sum.inl s)
      rcases s with s | s <;>
        rcases h : X.smoothing.toDiagram.1 _ with t | t <;> rw [Sum.map_inl, h] at this <;>
          exact this)
    (fun t => TemperleyLiebB.tensorPartner_apply X.smoothing.toDiagram.1
      (TemperleyLiebB.idPartner l) (Sum.inr (Sum.inl t)))
  exact ⟨h₁, h₂, Fin.sum_univ_one fun _ => X.shift⟩

/-- The diagram of a smoothing with strands added on the left. -/
theorem padLeft_toDiagram (X : ShiftedDotted R (N + N)) :
    ((BarNatan.padLeft R l N N).obj X).smoothing.toDiagram =
        (Diagram.id l).tensor X.smoothing.toDiagram ∧
      ((BarNatan.padLeft R l N N).obj X).smoothing.loopCount = X.smoothing.loopCount ∧
      ((BarNatan.padLeft R l N N).obj X).shift = X.shift := by
  obtain ⟨h₁, h₂⟩ := padArcs_smoothing (leftSplit l N) (leftSplit l N)
    (isDrawable_padArcs_left l N N) X.smoothing ((Diagram.id l).tensor X.smoothing.toDiagram)
    (fun s => by
      have := TemperleyLiebB.tensorPartner_apply (TemperleyLiebB.idPartner l)
        X.smoothing.toDiagram.1 (Sum.inr s)
      rcases s with s | s <;>
        rcases h : X.smoothing.toDiagram.1 _ with t | t <;> rw [Sum.map_inr, h] at this <;>
          exact this)
    (fun t => TemperleyLiebB.tensorPartner_apply (TemperleyLiebB.idPartner l)
      X.smoothing.toDiagram.1 (Sum.inl (Sum.inl t)))
  exact ⟨h₁, h₂, Fin.sum_univ_one fun _ => X.shift⟩

/-- **A box with strands added on the right** is a box on the same band. -/
theorem IsBandBox.padRight {m o : ℕ} {A : BddTangleComplex R N} (hA : IsBandBox m o A)
    (ho : o + m ≤ N) : IsBandBox m o (A.padRight l) where
  isZero_of_pos p hp := Functor.map_isZero (BarNatan.padRight R N N l).mapMat_
    (hA.isZero_of_pos p hp)
  exists_identity := by
    obtain ⟨z, hs, ⟨hd, hl⟩, hy⟩ := hA.exists_identity
    obtain ⟨h₁, h₂, h₃⟩ := padRight_toDiagram l ((A.1.X 0).X z)
    refine ⟨z, h₃.trans hs, ⟨?_, h₂.trans hl⟩, fun y hne => ?_⟩
    · refine h₁.trans ?_
      rw [hd, Diagram.tensor_id]
    · obtain ⟨i, hi, h₀, h₁', harc⟩ := hy y hne
      refine ⟨i, by omega, h₀, h₁', ?_⟩
      have := TemperleyLiebB.tensorPartner_apply ((A.1.X y.1).X y.2).smoothing.toDiagram.1
        (TemperleyLiebB.idPartner l) (Sum.inl (Sum.inl ⟨i, by omega⟩))
      rw [Sum.map_inl, harc] at this
      change ((BarNatan.padRight R N N l).obj ((A.1.X y.1).X y.2)).smoothing.toDiagram.1
        (Sum.inl ⟨i, by omega⟩) = _
      rw [(padRight_toDiagram l _).1]
      exact this
  straight y u hu := by
    change ((BarNatan.padRight R N N l).obj ((A.1.X y.1).X y.2)).smoothing.toDiagram.1
      (Sum.inl u) = _
    rw [(padRight_toDiagram l _).1]
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective u
    rcases v with v | v
    · have := TemperleyLiebB.tensorPartner_apply ((A.1.X y.1).X y.2).smoothing.toDiagram.1
        (TemperleyLiebB.idPartner l) (Sum.inl (Sum.inl v))
      rw [Sum.map_inl, hA.straight y v (by simpa using hu)] at this
      exact this
    · exact TemperleyLiebB.tensorPartner_apply ((A.1.X y.1).X y.2).smoothing.toDiagram.1
        (TemperleyLiebB.idPartner l) (Sum.inr (Sum.inl v))
  killed i h₀ h₁ := by
    have hi : i + 1 < N := by omega
    have h : N + l - 2 = N - 2 + l := by omega
    refine BddTangleComplex.killedAt_of_capTo h (by omega) ?_
    obtain ⟨e⟩ := nonempty_padRight_capTo (R := R) l rfl h hi (by omega) 0 0
    obtain ⟨f⟩ := nonempty_stackComplex_padArcs (R := R)
      (σa := (finSumFinEquiv : Fin N ⊕ Fin l ≃ _)) (σb := (finSumFinEquiv : Fin N ⊕ Fin l ≃ _))
      (σc := (finSumFinEquiv : Fin (N - 2) ⊕ Fin l ≃ _))
      (isDrawable_padArcs_right N N l) (isDrawable_padArcs_right N (N - 2) l)
      (isDrawable_padArcs_right N (N - 2) l) (Or.inl rfl)
      (boundedAbove_oneSummand 0 _) A.2 (boundedAbove_mapMat _ (boundedAbove_oneSummand 0 _))
      (boundedAbove_mapMat _ A.2)
    exact ((isContractibleOn_map_of_isContractibleComplex (BarNatan.padRight R N (N - 2) l).mapMat_
      ((hA.killed i h₀ h₁).capTo hi)).of_homotopyEquiv (HomotopyEquiv.ofIso (f.symm ≪≫
        stackComplexMapIso (Or.inl rfl) (boundedAbove_mapMat _ (boundedAbove_oneSummand 0 _))
          (boundedAbove_mapMat _ A.2) (boundedAbove_oneSummand 0 _) (A.padRight l).2 e
          (Iso.refl _)))).nonempty_homotopy

/-- **A box with strands added on the left** is a box on the moved band. -/
theorem IsBandBox.padLeft {m o : ℕ} {A : BddTangleComplex R N} (hA : IsBandBox m o A)
    (ho : o + m ≤ N) : IsBandBox m (l + o) (A.padLeft l) where
  isZero_of_pos p hp := Functor.map_isZero (BarNatan.padLeft R l N N).mapMat_
    (hA.isZero_of_pos p hp)
  exists_identity := by
    obtain ⟨z, hs, ⟨hd, hl⟩, hy⟩ := hA.exists_identity
    obtain ⟨h₁, h₂, h₃⟩ := padLeft_toDiagram l ((A.1.X 0).X z)
    refine ⟨z, h₃.trans hs, ⟨?_, h₂.trans hl⟩, fun y hne => ?_⟩
    · refine h₁.trans ?_
      rw [hd, Diagram.tensor_id]
    · obtain ⟨i, hi, h₀, h₁', harc⟩ := hy y hne
      refine ⟨l + i, by omega, by omega, by omega, ?_⟩
      have := TemperleyLiebB.tensorPartner_apply (TemperleyLiebB.idPartner l)
        ((A.1.X y.1).X y.2).smoothing.toDiagram.1 (Sum.inr (Sum.inl ⟨i, by omega⟩))
      rw [Sum.map_inr, harc] at this
      change ((BarNatan.padLeft R l N N).obj ((A.1.X y.1).X y.2)).smoothing.toDiagram.1
        (Sum.inl ⟨l + i, by omega⟩) = _
      rw [(padLeft_toDiagram l _).1]
      exact this
  straight y u hu := by
    change ((BarNatan.padLeft R l N N).obj ((A.1.X y.1).X y.2)).smoothing.toDiagram.1
      (Sum.inl u) = _
    rw [(padLeft_toDiagram l _).1]
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective u
    rcases v with v | v
    · exact TemperleyLiebB.tensorPartner_apply (TemperleyLiebB.idPartner l)
        ((A.1.X y.1).X y.2).smoothing.toDiagram.1 (Sum.inl (Sum.inl v))
    · have := TemperleyLiebB.tensorPartner_apply (TemperleyLiebB.idPartner l)
        ((A.1.X y.1).X y.2).smoothing.toDiagram.1 (Sum.inr (Sum.inl v))
      rw [Sum.map_inr, hA.straight y v (by simp at hu; omega)] at this
      exact this
  killed j h₀ h₁ := by
    obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by omega⟩
    have hi : i + 1 < N := by omega
    have h : l + N - 2 = l + (N - 2) := by omega
    refine BddTangleComplex.killedAt_of_capTo h (by omega) ?_
    obtain ⟨e⟩ := nonempty_padLeft_capTo (R := R) l rfl h hi (by omega) 0 0
    obtain ⟨f⟩ := nonempty_stackComplex_padArcs (R := R)
      (σa := leftSplit l N) (σb := leftSplit l N) (σc := leftSplit l (N - 2))
      (isDrawable_padArcs_left l N N) (isDrawable_padArcs_left l N (N - 2))
      (isDrawable_padArcs_left l N (N - 2)) (Or.inl rfl)
      (boundedAbove_oneSummand 0 _) A.2 (boundedAbove_mapMat _ (boundedAbove_oneSummand 0 _))
      (boundedAbove_mapMat _ A.2)
    exact ((isContractibleOn_map_of_isContractibleComplex (BarNatan.padLeft R l N (N - 2)).mapMat_
      ((hA.killed i (by omega) (by omega)).capTo hi)).of_homotopyEquiv
        (HomotopyEquiv.ofIso (f.symm ≪≫
        stackComplexMapIso (Or.inl rfl) (boundedAbove_mapMat _ (boundedAbove_oneSummand 0 _))
          (boundedAbove_mapMat _ A.2) (boundedAbove_oneSummand 0 _) (A.padLeft l).2 e
          (Iso.refl _)))).nonempty_homotopy

end BarNatan
