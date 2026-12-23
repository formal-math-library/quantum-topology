/-
Gluing two nice structures computes the morphisms out of the reflected words.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Cancellation
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Contraction
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Straightening
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Symmetry
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Words

/-!
# The algebra of the pairing theorem

For a word that does not turn, gluing with a nice structure gives the morphisms out of the word
with the directions `d` replaced by `3 - d` and the contragredient local system.  For turning
words gluing is not computed.  If a nice structure of a collection and one of the collection with
opposite directions both glue to the morphisms out of their duals, the turning words cancel and
gluing gives the morphisms out of the reflected collection.

## Main statements

* `BorderedFloer.CurvePairing.finrank_glueHomology_wordPiece`: one word that does not turn.
* `BorderedFloer.CurvePairing.finrank_glueHomology_eq_morphismHomology`: the collections.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveUniqueness CurveClassification CurveTwist CurveExistence

/-- Morphisms out of a sum. -/
theorem finrank_morphismHomology_sumTypeD {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Type*}
    [∀ c, Fintype (F c)] [∀ c, DecidableEq (F c)] (M : ∀ c, TypeD (F c)) {G : Type*} [Fintype G]
    [DecidableEq G] (X : TypeD G) :
    Module.finrank (ZMod 2) (homology (morphismDiff (sumTypeD M) X)) =
      ∑ c, Module.finrank (ZMod 2) (homology (morphismDiff (M c) X)) := by
  let e : G ≃ (_ : Unit) × G :=
    { toFun := fun x => ⟨(), x⟩
      invFun := Sigma.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : X.IsHomotopyEquivalent (sumTypeD fun _ : Unit => X) :=
    isHomotopyEquivalent_of_renaming e (fun _ => rfl) fun x y =>
      Matrix.blockDiagonal'_apply_eq (fun _ : Unit => X.δ) () x y
  rw [finrank_morphismHomology_congr_right h, finrank_morphismHomology_blocks _ M _ (fun _ => X)
    (fun _ => rfl) (fun _ => rfl) rfl rfl, Fintype.sum_prod_type]
  simp

/-- Equal words have structures with equal morphisms. -/
theorem finrank_morphismHomology_wordPiece_congr {k n : ℕ} {u v : Fin (k + 1) → ZMod 4}
    (h : u = v) (hu : IsReducedWord u) (hv : IsReducedWord v) (Φ : GL (Fin n) (ZMod 2)) {G : Type*}
    [Fintype G] [DecidableEq G] (X : TypeD G) :
    Module.finrank (ZMod 2) (homology (morphismDiff (wordPiece hu Φ) X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff (wordPiece hv Φ) X)) := by
  subst h
  rfl

/-- **A word that does not turn glued to a nice structure.** -/
theorem finrank_glueHomology_wordPiece {k n : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w)
    (hT : ¬ IsTurning w) (Φ : GL (Fin n) (ZMod 2)) (hw' : IsReducedWord fun i => 3 - w i)
    {G : Type*} [Fintype G] [DecidableEq G] {X : TypeD G} (hX : IsNice X) :
    Module.finrank (ZMod 2) (homology (glueDiff X (wordPiece hw Φ))) =
      Module.finrank (ZMod 2)
        (homology (morphismDiff (wordPiece hw' (transposeUnit Φ⁻¹)) X)) := by
  have hW := isDefined_wordPiece hw Φ
  have h := isHomotopyEquivalent_trans
    ((wordSystem w hw Φ).isHomotopyEquivalent_subdivision_shortcut hW)
    ((wordSystem w hw Φ).isHomotopyEquivalent_shortcut hW (isAcyclic_wordSystem hw Φ hT))
  rw [← finrank_glueHomology_congr_right hX h,
    finrank_glueHomology_comm hX (wordSystem w hw Φ).subdivision.isNice_typeD]
  exact (wordSystem w hw Φ).finrank_glueHomology_subdivision
    (isDefined_exchange_wordPiece hw Φ hw') X

open Classical in
/-- **The pairing of collections from gluing.**  The hypotheses are the values of gluing for a nice
structure of a collection and for one of the collection with opposite directions. -/
theorem finrank_glueHomology_eq_morphismHomology {r : ℕ} {k rk : Fin r → ℕ}
    {w : ∀ c, Fin (k c + 1) → ZMod 4} (hw : ∀ c, IsReducedWord (w c))
    (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) (hw₃ : ∀ c, IsReducedWord fun i => 3 - w c i)
    {G G' K : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] [Fintype K]
    [DecidableEq K] {N : TypeD G} {N' : TypeD G'} {X : TypeD K} (hN : IsNice N) (hN' : IsNice N')
    (hX : IsNice X) (hNw : N.IsHomotopyEquivalent (wordTypeD w hw Φ))
    (hN'w : N'.IsHomotopyEquivalent
      (wordTypeD (fun c i => w c i + 2) (fun c => isReducedWord_add_two (hw c)) Φ))
    (h : Module.finrank (ZMod 2) (homology (glueDiff N X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff (dual N) X)))
    (h' : Module.finrank (ZMod 2) (homology (glueDiff N' X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff (dual N') X))) :
    Module.finrank (ZMod 2) (homology (glueDiff N X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff
        (wordTypeD (fun c i => 3 - w c i) hw₃ fun c => transposeUnit (Φ c)⁻¹) X)) := by
  let hw₁ : ∀ c, IsReducedWord fun i => 1 - w c i := fun c => isReducedWord_exchange (hw c)
  let hw₂ : ∀ c, IsReducedWord fun i => w c i + 2 := fun c => isReducedWord_add_two (hw c)
  let P c := wordPiece (hw c) (Φ c)
  let P₂ c := wordPiece (hw₂ c) (Φ c)
  let g c := Module.finrank (ZMod 2) (homology (glueDiff X (P c)))
  let g₂ c := Module.finrank (ZMod 2) (homology (glueDiff X (P₂ c)))
  let u c := Module.finrank (ZMod 2)
    (homology (morphismDiff (wordPiece (hw₃ c) (transposeUnit (Φ c)⁻¹)) X))
  let v c := Module.finrank (ZMod 2)
    (homology (morphismDiff (wordPiece (hw₁ c) (transposeUnit (Φ c)⁻¹)) X))
  have hshift : ∀ c, (fun i => 1 - (w c i + 2)) = fun i => 3 - w c i := fun c => funext fun i => by
    generalize w c i = d
    revert d; decide
  -- both gluings by components
  have hglue : Module.finrank (ZMod 2) (homology (glueDiff N X)) = ∑ c, g c := by
    rw [finrank_glueHomology_comm hN hX, finrank_glueHomology_congr_right hX hNw]
    exact finrank_glueHomology_sumTypeD X P
  have hglue₂ : Module.finrank (ZMod 2) (homology (glueDiff N' X)) = ∑ c, g₂ c := by
    rw [finrank_glueHomology_comm hN' hX, finrank_glueHomology_congr_right hX hN'w]
    exact finrank_glueHomology_sumTypeD X P₂
  have hdual : Module.finrank (ZMod 2) (homology (morphismDiff (dual N) X)) = ∑ c, v c := by
    rw [finrank_morphismHomology_congr_left (isHomotopyEquivalent_trans
      (isHomotopyEquivalent_dual hNw) (isHomotopyEquivalent_dual_sumTypeD P)) X,
      finrank_morphismHomology_sumTypeD]
    exact Finset.sum_congr rfl fun c _ =>
      finrank_morphismHomology_congr_left (isHomotopyEquivalent_dual_wordPiece (hw c) (Φ c)) X
  have hdual₂ : Module.finrank (ZMod 2) (homology (morphismDiff (dual N') X)) = ∑ c, u c := by
    rw [finrank_morphismHomology_congr_left (isHomotopyEquivalent_trans
      (isHomotopyEquivalent_dual hN'w) (isHomotopyEquivalent_dual_sumTypeD P₂)) X,
      finrank_morphismHomology_sumTypeD]
    exact Finset.sum_congr rfl fun c _ =>
      (finrank_morphismHomology_congr_left
        (isHomotopyEquivalent_dual_wordPiece (hw₂ c) (Φ c)) X).trans
        (finrank_morphismHomology_wordPiece_congr (hshift c) _ (hw₃ c) _ X)
  -- the two kinds of components
  have hstraight : ∀ c, ¬ IsTurning (w c) → g c = u c ∧ g₂ c = v c := fun c hT => by
    refine ⟨finrank_glueHomology_wordPiece (hw c) hT (Φ c) (hw₃ c) hX, ?_⟩
    have hT₂ : ¬ IsTurning fun i => w c i + 2 := by
      rintro ⟨ε, hε, e⟩
      exact hT ⟨ε, hε, fun i => add_right_cancel ((e i).trans (add_right_comm _ _ _))⟩
    have e : (fun i => 3 - (w c i + 2)) = fun i => 1 - w c i := funext fun i => by
      generalize w c i = d
      revert d; decide
    have hred : IsReducedWord fun i => 3 - (w c i + 2) := e ▸ hw₁ c
    exact (finrank_glueHomology_wordPiece (hw₂ c) hT₂ (Φ c) hred hX).trans
      (finrank_morphismHomology_wordPiece_congr e _ (hw₁ c) _ X)
  have hturning : ∀ c, IsTurning (w c) → g₂ c = g c ∧ u c = v c := fun c hT => by
    refine ⟨finrank_glueHomology_congr_right hX
      (isHomotopyEquivalent_wordPiece_add_two (hw c) hT (Φ c)), ?_⟩
    have e : (fun i => 3 - w c i) = fun i => (1 - w c i) + 2 := funext fun i => by
      generalize w c i = d
      revert d; decide
    exact (finrank_morphismHomology_wordPiece_congr e (hw₃ c)
      (isReducedWord_add_two (hw₁ c)) _ X).trans (finrank_morphismHomology_congr_left
        (isHomotopyEquivalent_wordPiece_add_two (hw₁ c) (isTurning_one_sub hT) _) X)
  have hsum : Module.finrank (ZMod 2) (homology (morphismDiff
      (wordTypeD (fun c i => 3 - w c i) hw₃ fun c => transposeUnit (Φ c)⁻¹) X)) = ∑ c, u c :=
    finrank_morphismHomology_sumTypeD
      (fun c => wordPiece (hw₃ c) (transposeUnit (Φ c)⁻¹)) X
  rw [hglue, hdual] at h
  rw [hglue₂, hdual₂] at h'
  rw [hglue, hsum]
  have split : ∀ f : Fin r → ℕ, (∑ c ∈ Finset.univ.filter fun c => IsTurning (w c), f c) +
      (∑ c ∈ Finset.univ.filter fun c => ¬ IsTurning (w c), f c) = ∑ c, f c :=
    fun f => Finset.sum_filter_add_sum_filter_not _ _ _
  have e₁ : (∑ c ∈ Finset.univ.filter fun c => ¬ IsTurning (w c), g c) =
      ∑ c ∈ Finset.univ.filter fun c => ¬ IsTurning (w c), u c :=
    Finset.sum_congr rfl fun c hc => (hstraight c (Finset.mem_filter.1 hc).2).1
  have e₂ : (∑ c ∈ Finset.univ.filter fun c => ¬ IsTurning (w c), g₂ c) =
      ∑ c ∈ Finset.univ.filter fun c => ¬ IsTurning (w c), v c :=
    Finset.sum_congr rfl fun c hc => (hstraight c (Finset.mem_filter.1 hc).2).2
  have e₃ : (∑ c ∈ Finset.univ.filter fun c => IsTurning (w c), g₂ c) =
      ∑ c ∈ Finset.univ.filter fun c => IsTurning (w c), g c :=
    Finset.sum_congr rfl fun c hc => (hturning c (Finset.mem_filter.1 hc).2).1
  have e₄ : (∑ c ∈ Finset.univ.filter fun c => IsTurning (w c), u c) =
      ∑ c ∈ Finset.univ.filter fun c => IsTurning (w c), v c :=
    Finset.sum_congr rfl fun c hc => (hturning c (Finset.mem_filter.1 hc).2).2
  have := split g
  have := split g₂
  have := split u
  have := split v
  omega

end BorderedFloer.CurvePairing
