/-
The operation on complexes bounded above carries a degreewise split extension in one slot to a
degreewise split extension.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.Extension
import Canon.Khovanov.JonesWenzlProjector.Stacking

/-!
# Split extensions in one slot of a tensor-type operation

When in one slot `k` the complexes form a degreewise split extension and in every other slot the
maps are inverse to each other, the operation on complexes bounded above gives a degreewise split
extension.  The retraction and the section are the matrices induced by those in the slots.

## Main results

* `BarNatan.boundedAboveSplitting`: the extension.
* `BarNatan.stackSplittingTop`, `BarNatan.stackSplittingBot`: stacking with a fixed complex below
  or on top of a split extension.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

universe v v' u u'

open TwistedSum

section Slot

variable {A : Type u} [Category.{v} A] [Preadditive A] {c : ComplexShape ℤ}
variable {K L M : HomologicalComplex (Mat_ A) c}

/-- The matrix of a family of maps between chain objects of equal degrees. -/
def slotOf (f : ∀ p, K.X p ⟶ L.X p) : SlotMap K L :=
  fun p q => if h : p = q then f p ≫ (L.XIsoOfEq h).hom else 0

/-- Between equal degrees the matrix of a family is its member. -/
theorem slotOf_self (f : ∀ p, K.X p ⟶ L.X p) (p : ℤ) : slotOf f p p = f p := by
  rw [slotOf, dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

/-- Between different degrees the matrix of a family is zero. -/
theorem slotOf_of_ne (f : ∀ p, K.X p ⟶ L.X p) {p q : ℤ} (h : p ≠ q) : slotOf f p q = 0 :=
  dif_neg h

/-- The matrix of a family has degree zero. -/
theorem slotGraded_slotOf (f : ∀ p, K.X p ⟶ L.X p) : SlotGraded (slotOf f) 0 :=
  fun p q h => slotOf_of_ne f (by omega)

/-- The matrices of families compose degree by degree. -/
theorem slotThen_slotOf (f : ∀ p, K.X p ⟶ L.X p) (g : ∀ p, L.X p ⟶ M.X p) :
    slotThen (slotOf f) (slotOf g) 0 = slotOf (fun p => f p ≫ g p) := by
  funext p q
  simp only [slotThen]
  rw [add_zero, slotOf_self]
  by_cases h : p = q
  · subst h
    rw [slotOf_self, slotOf_self]
  · rw [slotOf_of_ne g h, slotOf_of_ne _ h, Limits.comp_zero]

/-- The matrix of a sum of families is the sum of the matrices. -/
theorem slotOf_add (f g : ∀ p, K.X p ⟶ L.X p) :
    slotOf (fun p => f p + g p) = slotOf f + slotOf g := by
  funext p q
  change _ = slotOf f p q + slotOf g p q
  by_cases h : p = q
  · subst h
    rw [slotOf_self, slotOf_self, slotOf_self]
  · rw [slotOf_of_ne _ h, slotOf_of_ne _ h, slotOf_of_ne _ h, add_zero]

end Slot

section Operation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {c : ComplexShape ℤ} {F : (∀ i, C i) ⥤ C'}
variable {Ω Ω' Ω'' : ∀ i, HomologicalComplex (Mat_ (C i)) c}
variable {hΩ : ∀ i, boundedAbove (Ω i)} {hΩ' : ∀ i, boundedAbove (Ω' i)}
  {hΩ'' : ∀ i, boundedAbove (Ω'' i)}

variable (F hΩ hΩ') in
/-- The map between the chain objects of one degree induced by families in every slot. -/
def aboveLevel (φ : ∀ i p, (Ω i).X p ⟶ (Ω' i).X p) (r : ℤ) :
    aboveObj F Ω hΩ r ⟶ aboveObj F Ω' hΩ' r :=
  aboveMat F hΩ hΩ' (fun _ => 1) (fun i => slotOf (φ i)) r r

/-- Induced maps compose. -/
theorem aboveLevel_comp (hF : IsSlotAdditive F) (φ : ∀ i p, (Ω i).X p ⟶ (Ω' i).X p)
    (ψ : ∀ i p, (Ω' i).X p ⟶ (Ω'' i).X p) (r : ℤ) :
    aboveLevel F hΩ hΩ' φ r ≫ aboveLevel F hΩ' hΩ'' ψ r =
      aboveLevel F hΩ hΩ'' (fun i p => φ i p ≫ ψ i p) r := by
  rw [aboveLevel, aboveLevel, aboveMat_comp hF _ _ _ _ (fun _ => 0)
    (fun l => slotGraded_slotOf (φ l)) (by simp)]
  exact congrArg₂ (fun σ φ => aboveMat F hΩ hΩ'' σ φ r r) (funext fun _ => one_mul 1)
    (funext fun l => slotThen_slotOf (φ l) (ψ l))

/-- Identities induce the identity. -/
theorem aboveLevel_id (hF : IsSlotAdditive F) (hc : StepsByOne c) (r : ℤ) :
    aboveLevel F hΩ hΩ (fun i p => 𝟙 ((Ω i).X p)) r = 𝟙 (aboveObj F Ω hΩ r) :=
  congrArg (fun f => HomologicalComplex.Hom.f f r) (boundedAboveMap_id hΩ hF hc)

/-- Induced maps are additive in each slot. -/
theorem aboveLevel_update_add (hF : IsSlotAdditive F) (φ : ∀ i p, (Ω i).X p ⟶ (Ω' i).X p)
    (k : ι) (a b : ∀ p, (Ω k).X p ⟶ (Ω' k).X p) (r : ℤ) :
    aboveLevel F hΩ hΩ' (Function.update φ k (fun p => a p + b p)) r =
      aboveLevel F hΩ hΩ' (Function.update φ k a) r +
        aboveLevel F hΩ hΩ' (Function.update φ k b) r := by
  have key : ∀ u : ∀ p, (Ω k).X p ⟶ (Ω' k).X p,
      (fun i => slotOf (Function.update φ k u i)) =
        Function.update (fun i => slotOf (φ i)) k (slotOf u) := fun u => funext fun l =>
    Function.apply_update (fun l (v : ∀ p, (Ω l).X p ⟶ (Ω' l).X p) => slotOf v) φ k u l
  simp only [aboveLevel, key, slotOf_add]
  exact aboveMat_update_add hF _ _ _ _ _ _ _

/-- Families that vanish in one slot induce zero. -/
theorem aboveLevel_eq_zero (hF : IsSlotAdditive F) (φ : ∀ i p, (Ω i).X p ⟶ (Ω' i).X p) (k : ι)
    (h : φ k = fun _ => 0) (r : ℤ) : aboveLevel F hΩ hΩ' φ r = 0 := by
  have h₁ := aboveLevel_update_add (hΩ := hΩ) (hΩ' := hΩ') hF φ k (fun _ => 0) (fun _ => 0) r
  simp only [add_zero] at h₁
  rw [← h, Function.update_eq_self] at h₁
  exact add_eq_left.1 h₁.symm

variable {ΩA ΩB ΩK : ∀ i, HomologicalComplex (Mat_ (C i)) c}

/-- **A split extension in one slot gives a split extension of the operation.** -/
def boundedAboveSplitting (hF : IsSlotAdditive F) (hc : StepsByOne c)
    (hA : ∀ i, boundedAbove (ΩA i)) (hB : ∀ i, boundedAbove (ΩB i))
    (hK : ∀ i, boundedAbove (ΩK i))
    (incl : ∀ i, ΩA i ⟶ ΩK i) (proj : ∀ i, ΩK i ⟶ ΩB i)
    (ret : ∀ i p, (ΩK i).X p ⟶ (ΩA i).X p) (sec : ∀ i p, (ΩB i).X p ⟶ (ΩK i).X p)
    (incl_ret : ∀ i p, (incl i).f p ≫ ret i p = 𝟙 ((ΩA i).X p))
    (sec_proj : ∀ i p, sec i p ≫ (proj i).f p = 𝟙 ((ΩB i).X p)) (k : ι)
    (total : ∀ p, ret k p ≫ (incl k).f p + (proj k).f p ≫ sec k p = 𝟙 ((ΩK k).X p))
    (incl_proj : ∀ p, (incl k).f p ≫ (proj k).f p = 0)
    (otherA : ∀ i, i ≠ k → ∀ p, ret i p ≫ (incl i).f p = 𝟙 ((ΩK i).X p))
    (otherB : ∀ i, i ≠ k → ∀ p, (proj i).f p ≫ sec i p = 𝟙 ((ΩK i).X p)) :
    Splitting (boundedAboveOperation F hF hc ΩA hA) (boundedAboveOperation F hF hc ΩB hB)
      (boundedAboveOperation F hF hc ΩK hK) where
  incl := boundedAboveMap hF hc hA hK incl
  proj := boundedAboveMap hF hc hK hB proj
  ret r := aboveLevel F hK hA ret r
  sec r := aboveLevel F hB hK sec r
  incl_ret r := by
    change aboveLevel F hA hK (fun i => (incl i).f) r ≫ aboveLevel F hK hA ret r =
      𝟙 (aboveObj F ΩA hA r)
    rw [aboveLevel_comp hF, ← aboveLevel_id hF hc]
    exact congrArg (fun φ => aboveLevel F hA hA φ r) (funext fun i => funext (incl_ret i))
  sec_proj r := by
    change aboveLevel F hB hK sec r ≫ aboveLevel F hK hB (fun i => (proj i).f) r =
      𝟙 (aboveObj F ΩB hB r)
    rw [aboveLevel_comp hF, ← aboveLevel_id hF hc]
    exact congrArg (fun φ => aboveLevel F hB hB φ r) (funext fun i => funext (sec_proj i))
  total r := by
    change aboveLevel F hK hA ret r ≫ aboveLevel F hA hK (fun i => (incl i).f) r +
      aboveLevel F hK hB (fun i => (proj i).f) r ≫ aboveLevel F hB hK sec r =
        𝟙 (aboveObj F ΩK hK r)
    rw [aboveLevel_comp hF, aboveLevel_comp hF, ← aboveLevel_id hF hc]
    have e : ∀ (φ : ∀ i p, (ΩK i).X p ⟶ (ΩK i).X p),
        (∀ i, i ≠ k → ∀ p, φ i p = 𝟙 ((ΩK i).X p)) →
        φ = Function.update (fun i p => 𝟙 ((ΩK i).X p)) k (φ k) := fun φ h => funext fun i => by
      by_cases hi : i = k
      · subst hi
        rw [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact funext (h i hi)
    rw [e _ otherA, e _ otherB, ← aboveLevel_update_add hF]
    refine congrArg (fun φ => aboveLevel F hK hK φ r) ?_
    rw [show (fun p => ret k p ≫ (incl k).f p + (proj k).f p ≫ sec k p) =
      fun p => 𝟙 ((ΩK k).X p) from funext total]
    exact Function.update_eq_self k (fun i p => 𝟙 ((ΩK i).X p))
  incl_proj r := by
    change aboveLevel F hA hK (fun i => (incl i).f) r ≫
      aboveLevel F hK hB (fun i => (proj i).f) r = 0
    rw [aboveLevel_comp hF]
    exact aboveLevel_eq_zero hF _ k (funext incl_proj) r

end Operation

section Stack

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ} (hc : StepsByOne sh)

/-- **Stacking a split extension on top of a fixed complex.** -/
def stackSplittingTop {A B K : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    (s : Splitting A B K) {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh}
    (hA : boundedAbove A) (hB : boundedAbove B) (hK : boundedAbove K) (hY : boundedAbove Y) :
    Splitting (stackComplex hc A Y hA hY) (stackComplex hc B Y hB hY)
      (stackComplex hc K Y hK hY) :=
  boundedAboveSplitting isSlotAdditive_stackOp hc _ _ _
    (fun i => match i with | ⟨0, _⟩ => s.incl | ⟨1, _⟩ => 𝟙 Y)
    (fun i => match i with | ⟨0, _⟩ => s.proj | ⟨1, _⟩ => 𝟙 Y)
    (fun i => match i with | ⟨0, _⟩ => s.ret | ⟨1, _⟩ => fun p => 𝟙 (Y.X p))
    (fun i => match i with | ⟨0, _⟩ => s.sec | ⟨1, _⟩ => fun p => 𝟙 (Y.X p))
    (fun i p => match i with
      | ⟨0, _⟩ => s.incl_ret p | ⟨1, _⟩ => Category.id_comp (𝟙 (Y.X p)))
    (fun i p => match i with
      | ⟨0, _⟩ => s.sec_proj p | ⟨1, _⟩ => Category.id_comp (𝟙 (Y.X p))) 0
    s.total s.incl_proj
    (fun i hi p => match i, hi with
      | ⟨0, _⟩, hi => absurd rfl hi | ⟨1, _⟩, _ => Category.id_comp (𝟙 (Y.X p)))
    (fun i hi p => match i, hi with
      | ⟨0, _⟩, hi => absurd rfl hi | ⟨1, _⟩, _ => Category.id_comp (𝟙 (Y.X p)))

/-- **Stacking a fixed complex on top of a split extension.** -/
def stackSplittingBot {A B K : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh}
    (s : Splitting A B K) {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    (hA : boundedAbove A) (hB : boundedAbove B) (hK : boundedAbove K) (hX : boundedAbove X) :
    Splitting (stackComplex hc X A hX hA) (stackComplex hc X B hX hB)
      (stackComplex hc X K hX hK) :=
  boundedAboveSplitting isSlotAdditive_stackOp hc _ _ _
    (fun i => match i with | ⟨0, _⟩ => 𝟙 X | ⟨1, _⟩ => s.incl)
    (fun i => match i with | ⟨0, _⟩ => 𝟙 X | ⟨1, _⟩ => s.proj)
    (fun i => match i with | ⟨0, _⟩ => fun p => 𝟙 (X.X p) | ⟨1, _⟩ => s.ret)
    (fun i => match i with | ⟨0, _⟩ => fun p => 𝟙 (X.X p) | ⟨1, _⟩ => s.sec)
    (fun i p => match i with
      | ⟨0, _⟩ => Category.id_comp (𝟙 (X.X p)) | ⟨1, _⟩ => s.incl_ret p)
    (fun i p => match i with
      | ⟨0, _⟩ => Category.id_comp (𝟙 (X.X p)) | ⟨1, _⟩ => s.sec_proj p) 1
    s.total s.incl_proj
    (fun i hi p => match i, hi with
      | ⟨0, _⟩, _ => Category.id_comp (𝟙 (X.X p)) | ⟨1, _⟩, hi => absurd rfl hi)
    (fun i hi p => match i, hi with
      | ⟨0, _⟩, _ => Category.id_comp (𝟙 (X.X p)) | ⟨1, _⟩, hi => absurd rfl hi)

end Stack

end BarNatan

end
