import Canon.Lemmas.FiniteTypeFoundations.Diagrams.LiftGaussian
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegralGlue
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegralPull
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OneStrandCircle
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Pinning

/-!
# Integrating out a circle of framing `±1` around one strand

With the strand turned and `ν⁻¹` on it, the cable of `ν` closes along the circle to `ν` on the
circle, so beside the value of the framed unknot it integrates to `U±`. Substituting the strand
for a strand followed by a parallel of the circle gives the series of the linked circle, as the
antiparallel part vanishes at the cup.

## Main results

* `FiniteTypeFoundations.isGaussianAlong_canonicalLift_of_closed_eq`: Gaussianity of the lift is
  read on the closing.
* `FiniteTypeFoundations.integratesTo_onCircle`: the split series integrates to `U±`.
* `FiniteTypeFoundations.glue_pull_splitCircle`: its image under the substitution.
* `FiniteTypeFoundations.integratesTo_oneStrandCircle`: the linked circle integrates to `U±`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Matrix OneStrandCircle
open StrandChord.CompletedChordAlgebra (pull glue supportedOn_pull SupportedOn IsComulSquare)

section Closing

variable {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  {L : Matrix S S ℚ} {Y Y' : CompletedChordAlgebra ℚ (C ⊕ S)}

/-- Two series with one closing along `S` are Gaussian along `S` with one matrix, if their
coproducts are their squares. -/
theorem isGaussianAlong_canonicalLift_of_closed_eq
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (C ⊕ S)) 0 Y = 1)
    (hG : IsGaussianAlong L (ofOpenSeries (C ⊕ S) (canonicalLift Y)))
    (hY' : IsComulSquare ℚ Y')
    (he : completedChordsToJacobi ℚ Sum.isRight Y' = completedChordsToJacobi ℚ Sum.isRight Y) :
    IsGaussianAlong L (ofOpenSeries (C ⊕ S) (canonicalLift Y')) := by
  refine isGaussianAlong_canonicalLift_of_lift hY' (by rw [he, completedChordsToJacobi_apply, h0])
    (G := canonicalLift Y) ?_ hG
  rw [he]
  exact isSymmetrizedLift_canonicalLift _ Y

end Closing

/-- The exponential of half a chord has its square as coproduct. -/
theorem isComulSquare_exp_smul_halfChord (c : ℚ) :
    IsComulSquare ℚ
      (GradedCompletion.exp (c • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)) := by
  unfold CompletedChordAlgebra.halfChord
  rw [smul_smul]
  exact CompletedChordAlgebra.isComulSquare_exp_smul_chord _ _ _

/-- The value of the framed unknot, cut open. -/
def framedCircle (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) :
    CompletedChordAlgebra ℚ (Fin 1) :=
  nu Φ * GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)

/-- The series that splits on the circle: `ν⁻¹` on the strand, the framed value of the circle,
and the cable of `ν` with the strand turned. -/
def splitCircle (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) :
    CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1) :=
  onStrand (StrandChord.zigzag ℚ Φ) * (onCircle (framedCircle Φ ε) * turn true (both (nu Φ)))

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
include hΦ hG

omit hΦ in
/-- The framed value of the circle has its square as coproduct and begins with `1`. -/
theorem isComulSquare_framedCircle (ε : ℤ) : IsComulSquare ℚ (framedCircle Φ ε) ∧
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0 (framedCircle Φ ε) = 1 :=
  ⟨(isComulSquare_nu hG.component_zero hG.comul_component).mul
      (isComulSquare_exp_smul_halfChord _),
    by rw [framedCircle, GradedCompletion.component_zero_mul,
      QTangleDecomposition.component_zero_nu Φ hG.component_zero, one_mul,
      GradedCompletion.component_zero_exp]⟩

/-- The circle alone integrates to `U±`. -/
theorem integratesTo_onCircle (ε : ℤ) :
    IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
      (onCircle (nu Φ * framedCircle Φ ε)) (unknotFactor Φ ε) 1 := by
  have hn := isComulSquare_nu hG.component_zero hG.comul_component
  have hm : ∀ {x y : CompletedChordAlgebra ℚ (Fin 1)},
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0 x = 1 →
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0 y = 1 →
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 x = 0 →
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 (x * y) =
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 y := fun hx hy h1 => by
    rw [GradedCompletion.component_one_mul_eq_add hx hy, h1, zero_add]
  have hone1 := QTangleDecomposition.component_one_nu Φ hG.component_zero
    (component_one_of_isAssociator hΦ)
  have hL : IsGaussianAlong (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
      (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
        (openSeries (framedUnknotSeries Φ ε))) := by
    refine isGaussianAlong_canonicalLift (a := nu Φ * framedCircle Φ ε)
      (hn.mul (isComulSquare_framedCircle hG ε).1) (by ext i j; rfl) (fun _ => false) fun x y => ?_
    obtain rfl : x = 0 := Subsingleton.elim _ _
    obtain rfl : y = 0 := Subsingleton.elim _ _
    rw [completedChordsToJacobi_apply, hm (QTangleDecomposition.component_zero_nu Φ hG.component_zero)
      (isComulSquare_framedCircle hG ε).2 hone1, framedCircle,
      hm (QTangleDecomposition.component_zero_nu Φ hG.component_zero)
        (GradedCompletion.component_zero_exp _) hone1, GradedCompletion.component_one_exp,
      map_smul, CompletedChordAlgebra.component_halfChord, if_pos rfl, map_smul, map_smul,
      map_smul, chordsToJacobi_of, map_smul, TangleSpace.chordCount_of, numLegs_chord_self,
      if_pos ⟨Fintype.card_fin 0, rfl⟩, if_pos rfl]
    simp [mul_comm]
  let e : Fin 1 ⊕ Empty ≃ Empty ⊕ Fin 1 := Equiv.sumComm _ _
  have hb := ofOpenSeries_canonicalLift_beside e (nu Φ * framedCircle Φ ε) 1
  rw [map_one, mul_one, ofOpenSeries_canonicalLift_one, map_one, mul_one,
    show e ∘ Sum.inl = (Sum.inr : Fin 1 → Empty ⊕ Fin 1) from rfl] at hb
  have hbase : IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
      (pull ℚ (fun x => (e.symm x).getLeft?) (nu Φ * framedCircle Φ ε)) (unknotFactor Φ ε)
      (1 : CompletedChordAlgebra ℚ Empty) := by
    refine ⟨hb.symm ▸ hL, ?_⟩
    rw [hb, ofOpenSeries_canonicalLift_one, mul_one, show (Empty.elim : Empty → Empty) = id from funext fun z => z.elim,
      JacobiSeries.recolour_id_apply]
    rfl
  have h := hbase.beside (1 : CompletedChordAlgebra ℚ (Fin 1)) (Equiv.emptySum Empty (Fin 1))
    (e' := ((Equiv.emptySum Empty (Fin 1)).sumCongr (Equiv.refl _)).trans (Equiv.sumComm _ _))
    (fun c => c.elim) (fun _ => rfl) (fun _ => rfl)
  simp only [map_one, mul_one, CompletedChordAlgebra.pull_pull] at h
  refine (congrArg (fun f => IntegratesTo _ (pull ℚ f _) _ _) (funext fun c => ?_)).mp h
  rcases c with c | c <;> simp [e, singleStrand, Subsingleton.elim c 0, Equiv.sumCongr]

/-- The split series closes to the framed circle. -/
theorem completedChordsToJacobi_splitCircle (ε : ℤ) :
    completedChordsToJacobi ℚ Sum.isRight (splitCircle Φ ε) =
      completedChordsToJacobi ℚ Sum.isRight (onCircle (nu Φ * framedCircle Φ ε)) := by
  rw [splitCircle, completedChordsToJacobi_single_congr _ _
    (completedChordsToJacobi_single_congr _ _ (completedChordsToJacobi_turn_pull_nu hΦ hG))]
  refine congrArg _ ?_
  rw [← mul_assoc (onCircle _), (QTangleDecomposition.commute_completed_pull_single _ _
      (onStrand (nu Φ))).eq, ← mul_assoc, ← mul_assoc, ← map_mul, zigzag_mul_nu hΦ hG, map_one,
    one_mul, (QTangleDecomposition.commute_completed_pull_single (Sum.inr 0) (framedCircle Φ ε)
      (onCircle (nu Φ))).eq, ← map_mul]

/-- The split series has its square as coproduct and begins with `1`. -/
theorem isComulSquare_splitCircle (ε : ℤ) : IsComulSquare ℚ (splitCircle Φ ε) ∧
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1 ⊕ Fin 1)) 0
      (splitCircle Φ ε) = 1 := by
  obtain ⟨hs, h0⟩ := isComulSquare_framedCircle hG ε
  refine ⟨((isComulSquare_zigzag hG.isComulSquare).pull _).mul ((hs.pull _).mul
    (((isComulSquare_nu hG.component_zero hG.comul_component).pull _).glue _ _)), ?_⟩
  simp only [splitCircle, GradedCompletion.component_zero_mul, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_glue, component_zero_zigzag hΦ, h0, map_one, one_mul,
    QTangleDecomposition.component_zero_nu Φ hG.component_zero]
  exact ChordAlgebra.glue_one (fun a b h => (Prod.mk.inj h).1) _

omit hΦ in
/-- The series of the linked circle has its square as coproduct. -/
theorem isComulSquare_oneStrandCircle (hΦ : IsAssociator ℚ Φ) (ε : ℤ) :
    IsComulSquare ℚ (oneStrandCircle Φ ε) := by
  have hinv : IsComulSquare ℚ (Ring.inverse Φ) := by
    rw [← hΦ.val_unit, Ring.inverse_unit]
    exact hG.isComulSquare.pull _
  exact (((hG.isComulSquare.mul ((isComulSquare_exp_smul_halfChord _).pull _)).mul hinv).glue
    _ _).mul (((isComulSquare_nu hG.component_zero hG.comul_component).mul
      (isComulSquare_nu hG.component_zero hG.comul_component)).pull _)

omit hΦ hG in
/-- **The substitution carries the split series to that of the linked circle**: the part on the
antiparallel pieces vanishes at the cup. -/
theorem glue_pull_splitCircle (ε : ℤ) :
    glue ℚ (Sum.elim (fun c : Fin 2 => ((Sum.inl 0 : Fin 1 ⊕ Fin 1), (c : ℕ)))
        fun s : Fin 1 => (Sum.inr s, 0)) (fun _ => false)
      (pull ℚ (Sum.elim ![some (Sum.inl 0), some (Sum.inr 0)] fun _ => some (Sum.inr 0))
        (splitCircle Φ ε)) =
      onStrand (StrandChord.zigzag ℚ Φ) *
        (both (framedCircle Φ ε) * onCircle (nu Φ)) := by
  let f : Fin 2 ⊕ Fin 1 → Option (Fin 1 ⊕ Fin 1) :=
    Sum.elim ![some (Sum.inl 0), some (Sum.inr 0)] fun _ => some (Sum.inr 0)
  let P : Fin 2 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) × ℕ :=
    Sum.elim (fun c : Fin 2 => (Sum.inl 0, (c : ℕ))) fun s : Fin 1 => (Sum.inr s, 0)
  let r : Fin 2 ⊕ Fin 1 → Bool := Sum.elim ![true, false] fun _ => false
  let cc : Fin 2 ⊕ Fin 1 → Option (Fin 1) := Sum.elim ![none, some 0] fun _ => some 0
  have hP : Function.Injective P := by decide
  have hid : Function.Injective fun z : Fin 2 ⊕ Fin 1 => (z, 0) := fun a b h => (Prod.mk.inj h).1
  have hlam : pull ℚ f (onStrand (StrandChord.zigzag ℚ Φ)) =
      pull ℚ (Sum.elim ![some (Sum.inl 0), none] fun _ => some (Sum.inr 0) :
        Fin 2 ⊕ Fin 1 → Option (Fin 1 ⊕ Fin 1)) (onStrand (StrandChord.zigzag ℚ Φ)) := by
    rw [CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull]
    exact congrArg (fun g => pull ℚ g _) (by decide)
  have hturn : pull ℚ f (turn true (both (nu Φ))) =
      glue ℚ (fun z => (z, 0)) r (pull ℚ (fun _ => some 0) (nu Φ)) := by
    rw [turn, CompletedChordAlgebra.pull_glue ℚ (fun a b h => (Prod.mk.inj h).1) hid (g := f)
      (r' := r) (f := f) (by decide) (by decide), CompletedChordAlgebra.pull_pull]
    exact congrArg (fun g => glue ℚ _ _ (pull ℚ g _)) (by decide)
  have hcirc : pull ℚ f (onCircle (framedCircle Φ ε)) = pull ℚ cc (framedCircle Φ ε) := by
    rw [CompletedChordAlgebra.pull_pull]
    exact congrArg (fun g => pull ℚ g _) (by decide)
  have hfix : glue ℚ (fun z => (z, 0)) r (pull ℚ cc (framedCircle Φ ε)) =
      pull ℚ cc (framedCircle Φ ε) := GradedCompletion.ext fun d => by
    rw [CompletedChordAlgebra.component_glue]
    exact ChordAlgebra.glue_eq_self_of_mem_supportedOn hid
      (S := {z | cc z ≠ none}) (fun z hz => ⟨rfl, by revert hz; revert z; decide⟩)
      (supportedOn_pull cc (framedCircle Φ ε) d)
  have hmerge : pull ℚ cc (framedCircle Φ ε) *
      glue ℚ (fun z => (z, 0)) r (pull ℚ (fun _ => some 0) (nu Φ)) =
      glue ℚ (fun z => (z, 0)) r
        (pull ℚ cc (framedCircle Φ ε) * pull ℚ (fun _ => some 0) (nu Φ)) := by
    rw [CompletedChordAlgebra.glue_mul_of_last hid (S := {z | cc z ≠ none})
      (fun z hz => ⟨by revert hz; revert z; decide, fun a ha h => absurd h ha⟩)
      (supportedOn_pull cc (framedCircle Φ ε)), hfix]
  have hsupp : SupportedOn ℚ {(Sum.inl 0 : Fin 2 ⊕ Fin 1)}
      (pull ℚ f (onStrand (StrandChord.zigzag ℚ Φ))) := by
    rw [CompletedChordAlgebra.pull_pull]
    refine (supportedOn_pull _ _).mono fun z hz => ?_
    revert hz
    revert z
    decide
  have hcup : CompletedChordAlgebra.glue ℚ P r
        (pull ℚ cc (framedCircle Φ ε) * pull ℚ (fun _ => some 0) (nu Φ)) =
      both (framedCircle Φ ε) * onCircle (nu Φ) := by
    rw [CompletedChordAlgebra.glue_mul_pull_of_isCup ℚ hP (u := Sum.inl 1) (y := Sum.inl 0)
      ⟨rfl, by decide, rfl, rfl, by decide⟩ rfl]
    have e : pull ℚ cc (framedCircle Φ ε) * pull ℚ (fun a : Fin 2 ⊕ Fin 1 =>
          if a = Sum.inl 1 ∨ a = Sum.inl 0 then none else some 0) (nu Φ) =
        pull ℚ (Sum.elim ![none, some (Sum.inl 0)] fun _ => some (Sum.inr 0) :
          Fin 2 ⊕ Fin 1 → Option (Fin 1 ⊕ Fin 1))
          (both (framedCircle Φ ε) * onCircle (nu Φ)) := by
      rw [map_mul, CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull]
      exact congrArg₂ (fun g h => pull ℚ g _ * pull ℚ h _) (by decide) (by decide)
    rw [e]
    exact glue_pull_eq_self ℚ hP r (e := Sum.elim (fun _ => Sum.inl 1) fun _ => Sum.inr 0)
      (by decide) (by decide) (by decide) _
  show glue ℚ P (fun _ => false) (pull ℚ f (splitCircle Φ ε)) = _
  rw [splitCircle, show pull ℚ f (onStrand (StrandChord.zigzag ℚ Φ) *
        (onCircle (framedCircle Φ ε) * turn true (both (nu Φ)))) =
      pull ℚ f (onStrand (StrandChord.zigzag ℚ Φ)) *
        (pull ℚ f (onCircle (framedCircle Φ ε)) * pull ℚ f (turn true (both (nu Φ)))) by
      simp only [map_mul], hturn, hcirc, hmerge]
  have hc : Commute (pull ℚ f (onStrand (StrandChord.zigzag ℚ Φ))) (glue ℚ (fun z => (z, 0)) r
      (pull ℚ cc (framedCircle Φ ε) * pull ℚ (fun _ => some 0) (nu Φ))) := by
    rw [CompletedChordAlgebra.pull_pull]
    rw [show (fun c => (f c).bind (singleStrand (Sum.inl 0))) = singleStrand (Sum.inl 0) from
      by decide]
    exact QTangleDecomposition.commute_completed_pull_single _ _ _
  rw [hc.eq, CompletedChordAlgebra.glue_mul_of_first hP
      (S := {(Sum.inl 0 : Fin 2 ⊕ Fin 1)}) (fun b hb => ⟨rfl, by subst hb; decide⟩) _ hsupp,
    CompletedChordAlgebra.glue_glue ℚ hid hP r (fun _ => false) hP (fun _ => rfl)
      (fun _ _ _ h => Or.inl h) (fun a => (Bool.xor_false _).symm), hcup, hlam,
    glue_pull_eq_self ℚ hP _ (e := Sum.elim (fun _ => Sum.inl 0) fun _ => Sum.inr 0)
      (by decide) (fun _ => rfl) (by decide)]
  exact (QTangleDecomposition.commute_completed_pull_single _ _ _).eq.symm

/-- **A circle of framing `±1` around one strand integrates to `U±`** times the bare strand. -/
theorem integratesTo_oneStrandCircle {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ)) (oneStrandCircle Φ ε)
      (unknotFactor Φ ε) 1 := by
  have hdet : (Matrix.of fun _ _ : Fin 1 => (ε : ℚ)).det ≠ 0 := by
    rcases hε with rfl | rfl <;> simp
  have hbase := integratesTo_onCircle hΦ hG ε
  have hcl := completedChordsToJacobi_splitCircle hΦ hG ε
  have hb0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1 ⊕ Fin 1)) 0
      (onCircle (nu Φ * framedCircle Φ ε)) = 1 := by
    rw [CompletedChordAlgebra.component_pull, GradedCompletion.component_zero_mul,
      QTangleDecomposition.component_zero_nu Φ hG.component_zero, (isComulSquare_framedCircle hG ε).2,
      one_mul, map_one]
  obtain ⟨hs, hs0⟩ := isComulSquare_splitCircle hΦ hG ε
  have hsplit := hbase.congr hdet
    (isGaussianAlong_canonicalLift_of_closed_eq hb0 hbase.gaussian hs hcl) hcl.symm
  have hpulled := hsplit.pull hdet
    (Sum.elim ![some (Sum.inl 0), some (Sum.inr 0)] fun _ : Fin 1 => some (Sum.inr 0))
    (fun s => by rw [Subsingleton.elim s 0]; rfl)
  rw [map_one] at hpulled
  have himg := hpulled.glue (fun c : Fin 2 => ((0 : Fin 1), (c : ℕ))) (by decide)
    fun x => ⟨0, Subsingleton.elim _ _⟩
  rw [CompletedChordAlgebra.glue_one (by decide), glue_pull_splitCircle] at himg
  have h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1 ⊕ Fin 1)) 0
      (onStrand (StrandChord.zigzag ℚ Φ) * (both (framedCircle Φ ε) * onCircle (nu Φ))) = 1 := by
    simp only [GradedCompletion.component_zero_mul, CompletedChordAlgebra.component_pull,
      component_zero_zigzag hΦ, (isComulSquare_framedCircle hG ε).2,
      QTangleDecomposition.component_zero_nu Φ hG.component_zero, map_one, mul_one]
  have hosc := completedChordsToJacobi_oneStrandCircle hΦ hG ε
  rw [← (QTangleDecomposition.commute_completed_pull_single (Sum.inr 0) (nu Φ)
    (both (framedCircle Φ ε))).eq] at himg h0
  exact himg.congr hdet (isGaussianAlong_canonicalLift_of_closed_eq h0 himg.gaussian
    (isComulSquare_oneStrandCircle hG hΦ ε) hosc) hosc.symm

end FiniteTypeFoundations

end
