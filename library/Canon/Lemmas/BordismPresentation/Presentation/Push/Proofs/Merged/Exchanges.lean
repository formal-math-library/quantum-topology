/-
Exchanges of neighbouring pairs of a merged state as merged cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.SelfSwaps

/-!
# Exchanges of neighbouring pairs

Two neighbouring pairs of a merged state change places, of different colours or of one.  In both
cases the exchange is a merged cell with its inverse, and any two lists of colours with the same
counts are joined by exchanges.

## Main definitions

* `Push.PairSwap`: the exchanges of neighbouring pairs in a list of colours.

## Main results

* `Push.PairSwap.isMergedCell`: exchanges and their inverses are merged cells.
* `Push.exists_swaps_of_perm`: permuted lists of colours are joined by exchanges.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The exchanges of two neighbouring pairs in a list of colours. -/
inductive PairSwap : ∀ l l' : List (Fin q),
    (pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')) → Prop
  /-- The two newest change places. -/
  | head (c d : Fin q) (l : List (Fin q)) :
      PairSwap (c :: d :: l) (d :: c :: l) (swapRun D c d (loopsOf l))
  /-- A further pair in front. -/
  | cons (x : Fin q) {l l' : List (Fin q)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')} :
      PairSwap l l' κ → PairSwap (x :: l) (x :: l') (whiskerLeftIso _ κ)

variable {D}

/-- An exchange is one of different colours or one within a colour. -/
theorem PairSwap.elim {l l' : List (Fin q)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')}
    (hκ : PairSwap D l l' κ)
    {P : ∀ l l' : List (Fin q), (pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')) → Prop}
    (hd : ∀ {m m' : List (Fin q)} {μ : pairsRun D (loopsOf m) ≅ pairsRun D (loopsOf m')},
      Swaps D m m' μ → P m m' μ)
    (hs : ∀ {m : List (Fin q)} {μ : pairsRun D (loopsOf m) ≅ pairsRun D (loopsOf m)},
      SelfSwap D m μ → P m m μ) : P l l' κ := by
  induction hκ generalizing P with
  | head c d l =>
    by_cases h : c = d
    · subst h
      exact hs (.head c l)
    · exact hd (.head h l)
  | cons x _ ih =>
    exact ih (P := fun m m' μ => P (x :: m) (x :: m') (whiskerLeftIso _ μ))
      (fun hm => hd (hm.cons x)) (fun hm => hs (hm.cons x))

/-- **Exchanges and their inverses are merged cells**, once those of different colours cancel
and those within a component are
composites of standard cells. -/
theorem PairSwap.isMergedCell (hR : D.IsRibbon) (h : D.RigidityLaw)
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    {l l' : List (Fin q)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')}
    (hκ : PairSwap D l l' κ) :
    IsMergedCell D h (IsStandardCell D hR) ⟨q, PUnit.unit, loopsOf l⟩ ⟨q, PUnit.unit, loopsOf l'⟩
        (pairsCell.{w, v, u₁, u} κ).hom ∧
      IsMergedCell D h (IsStandardCell D hR) ⟨q, PUnit.unit, loopsOf l'⟩
        ⟨q, PUnit.unit, loopsOf l⟩ (pairsCell.{w, v, u₁, u} κ).inv := by
  refine hκ.elim (P := fun l l' κ =>
    IsMergedCell D h (IsStandardCell D hR) ⟨q, PUnit.unit, loopsOf l⟩ ⟨q, PUnit.unit, loopsOf l'⟩
        (pairsCell.{w, v, u₁, u} κ).hom ∧
      IsMergedCell D h (IsStandardCell D hR) ⟨q, PUnit.unit, loopsOf l'⟩
        ⟨q, PUnit.unit, loopsOf l⟩ (pairsCell.{w, v, u₁, u} κ).inv)
    (fun {m m' μ} hm => ?_) (fun hm => hm.isMergedCell hnat h hsame)
  obtain ⟨e, he⟩ := hm.mergedIso_eq hnat hinv h
  have hc : ∀ {cs cs' : List ℕ} (e : cs = cs'), IsComposite D (IsStandardCell D hR)
      (eqToHom (congrArg (StandardHandle.closed D) e)) := by
    rintro cs cs' rfl
    exact .id _
  refine ⟨isMergedCell_iff.2 ?_, isMergedCell_iff.2 ?_⟩
  · rw [he, Iso.inv_hom_id_assoc]
    exact hc e
  · have he' : (pairsCell.{w, v, u₁, u} μ).inv ≫ (mergedIso D h q m).hom =
        (mergedIso D h q m').hom ≫ eqToHom (congrArg (StandardHandle.closed D) e.symm) := by
      rw [Iso.inv_comp_eq, reassoc_of% he, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [he', Iso.inv_hom_id_assoc]
    exact hc e.symm

/-- Lists of colours which are permuted are joined by exchanges of different colours. -/
theorem exists_swaps_of_perm {l l' : List (Fin q)} (hp : l.Perm l') :
    Relation.ReflTransGen (fun m m' => ∃ μ, Swaps D m m' μ) l l' := by
  induction hp with
  | nil => exact .refl
  | @cons x _ _ _ ih => exact ih.lift (List.cons x) fun _ _ ⟨_, hμ⟩ => ⟨_, hμ.cons x⟩
  | swap x y l =>
    by_cases hxy : y = x
    · subst hxy
      exact .refl
    · exact .single ⟨_, .head hxy l⟩
  | trans _ _ ih ih' => exact ih.trans ih'

end BordismPresentation.Push
