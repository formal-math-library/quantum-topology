/-
Other positions of decorated curves have the same type D structures.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Collection

/-!
# Positions and type D structures

If each curve of a second collection is homotopic to the curve with its index in a first one,
possibly run backwards with the inverse local system, the words of the second collection are those
of the first or their reversals, so the two collections have the same type D structures.  This
holds for pulled tight positions.

## Main definitions

* `BorderedFloer.CurvePairing.IsHomotopic`: homotopic decorated curves.

## Main statements

* `BorderedFloer.CurvePairing.isTypeDOfCurves_of_parallel`: curves parallel to words.
* `BorderedFloer.CurvePairing.isTypeDOfCurves_of_isHomotopic`: the transfer.
* `BorderedFloer.CurvePairing.isTypeDOfCurves_of_isImage`: pulled tight positions.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus CurveUniqueness

/-- Curves parallel to the curves of words with conjugate local systems, inverted for reversed
curves, have the type D structures of the words. -/
theorem isTypeDOfCurves_of_parallel {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {r : ℕ}
    {k rk : Fin r → ℕ} {w : ∀ c, Fin (k c + 1) → ZMod 4} (hw : ∀ c, IsReducedWord (w c))
    {Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)} {D : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hH : IsTorusChange H) (N' : TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))))
    (hidem : ∀ x, N'.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1)
    (hδ : N'.δ = Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c))
    (heq : N.IsHomotopyEquivalent N')
    (hpar : ∀ c, ∃ e : (Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2] (Fin (D c).rank → ZMod 2),
      (IsFreelyHomotopic (fun t => H.symm ((D c).curve t)) (wordCurve (w c)) ∧
          ∀ u, e ((Φ c).1.mulVec u) = (D c).monodromy.1.mulVec (e u)) ∨
        (IsFreelyHomotopic (fun t => H.symm ((D c).curve t)) (fun t => wordCurve (w c) (-t)) ∧
          ∀ u, e ((Φ c).1.mulVec u) = ((D c).monodromy⁻¹).1.mulVec (e u))) :
    IsTypeDOfCurves N D H := by
  classical
  have hex : ∀ c, ∃ (d : Bool) (e : (Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2] (Fin (D c).rank → ZMod 2))
      (v : Fin (k c + 1) → ZMod 4),
      IsReducedWord v ∧ IsFreelyHomotopic (fun t => H.symm ((D c).curve t)) (wordCurve v) ∧
      (if d then IsFreelyHomotopic (wordCurve (w c)) (wordCurve v)
        else IsFreelyHomotopic (wordCurve (w c)) fun t => wordCurve v (-t)) ∧
      ∀ u, e ((Φ c).1.mulVec u) =
        if d then (D c).monodromy.1.mulVec (e u) else ((D c).monodromy⁻¹).1.mulVec (e u) := by
    intro c
    obtain ⟨e, ⟨h, he⟩ | ⟨h, he⟩⟩ := hpar c
    · exact ⟨true, e, w c, hw c, h, isFreelyHomotopic_refl (isClosedCurve_wordCurve _), he⟩
    · have hrev := isFreelyHomotopic_wordCurve_reverse (w c)
      refine ⟨false, e, _, isReducedWord_rev (hw c), isFreelyHomotopic_trans h hrev, ?_, he⟩
      have := isFreelyHomotopic_reverse hrev
      simpa using this
  choose d e v hv hhom hwords he using hex
  choose pos hletter hpos using fun c =>
    exists_pos_of_parallel (hw c) (hv c) (d c) (hwords c)
  let one : ∀ b : Fin r, Unique {c : Fin r // id c = b} := fun b =>
    ⟨⟨⟨b, rfl⟩⟩, fun c => Subtype.ext c.2⟩
  let total : ∀ b : Fin r, ((c : {c : Fin r // id c = b}) → Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (D b).rank → ZMod 2) := fun b =>
    (LinearEquiv.piUnique (ZMod 2)
      (fun c : {c : Fin r // id c = b} => Fin (rk c) → ZMod 2)).trans (e b)
  have htotal : ∀ (b : Fin r) (c : {c : Fin r // id c = b}) u,
      total b (Pi.single c ((Φ c.1).1.mulVec u)) =
        if d c.1 then (D b).monodromy.1.mulVec (total b (Pi.single c u))
        else ((D b).monodromy⁻¹).1.mulVec (total b (Pi.single c u)) := by
    rintro b ⟨c, rfl⟩ u
    have key : ∀ x, total (id c) (Pi.single ⟨c, rfl⟩ x) = e c x := fun x => by
      show e c ((Pi.single (⟨c, rfl⟩ : {a : Fin r // id a = id c}) x :
        (a : {a : Fin r // id a = id c}) → Fin (rk a) → ZMod 2) ⟨c, rfl⟩) = e c x
      rw [Pi.single_eq_same]
    rw [key, key]
    exact he c u
  let F : WordFold w (fun c => Φ c) v (fun c => (D c).monodromy) :=
    { image := id
      dir := d
      pos := pos
      letter := hletter
      pos_add_one := hpos
      mark := fun c => (pos c).symm (if d c then Fin.last _ else 0)
      pos_mark := fun c => (pos c).apply_symm_apply _
      sum := total
      sum_single := htotal }
  refine ⟨hH, k, v, wordTypeD v hv fun c => (D c).monodromy, fun c => ⟨hv c, hhom c⟩,
    fun _ => rfl, rfl, CurveExistence.isHomotopyEquivalent_trans heq ?_⟩
  exact F.isHomotopyEquivalent hw hv N' hidem hδ _ (fun _ => rfl) rfl

/-- The decorated curves are homotopic: their curves are freely homotopic, one of them possibly
reversed, and their automorphisms are conjugate, one of them inverted when its curve is reversed. -/
def IsHomotopic (c c' : DecoratedCurve) : Prop :=
  ∃ e : (Fin c.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c'.rank → ZMod 2),
    (IsFreelyHomotopic c.curve c'.curve ∧ ∀ v,
        e ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec v) =
          (c'.monodromy : Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)).mulVec (e v)) ∨
      (IsFreelyHomotopic c.curve (fun t => c'.curve (-t)) ∧ ∀ v,
        e ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec v) =
          ((c'.monodromy⁻¹ : GL (Fin c'.rank) (ZMod 2)) :
            Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)).mulVec (e v))

/-- Homotopic collections of decorated curves have the same type D structures. -/
theorem isTypeDOfCurves_of_isHomotopic {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    {r : ℕ} {C D : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hCD : ∀ c, IsHomotopic (C c) (D c)) (hN : IsTypeDOfCurves N C H) :
    IsTypeDOfCurves N D H := by
  obtain ⟨hH, k, w, N', hw, hidem, hδ, heq⟩ := hN
  refine isTypeDOfCurves_of_parallel (fun c => (hw c).1) hH N' hidem hδ heq fun c => ?_
  obtain ⟨e, ⟨h, he⟩ | ⟨h, he⟩⟩ := hCD c
  · exact ⟨e, Or.inl ⟨isFreelyHomotopic_trans
      (isFreelyHomotopic_torusChange (isTorusChange_symm hH) (isFreelyHomotopic_symm h))
      (hw c).2, he⟩⟩
  · have hback := isFreelyHomotopic_reverse (isFreelyHomotopic_trans
      (isFreelyHomotopic_torusChange (isTorusChange_symm hH) (isFreelyHomotopic_symm h))
      (hw c).2)
    simp only [neg_neg] at hback
    exact ⟨e, Or.inr ⟨hback, he⟩⟩

/-- A pulled tight position of each curve gives a collection with the same type D structures. -/
theorem isTypeDOfCurves_of_isImage {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {r : ℕ}
    {C D : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hCD : ∀ c, (C c).IsImage id (D c)) (hN : IsTypeDOfCurves N C H) :
    IsTypeDOfCurves N D H :=
  isTypeDOfCurves_of_isHomotopic (fun c => (hCD c).2.2) hN

end BorderedFloer.CurvePairing
