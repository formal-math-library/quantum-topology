import Canon.AlgebraicTopology.SimplexCategory.Graphical
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.Functor.Currying

open CategoryTheory Limits Simplicial Opposite

namespace FinLinOrd.Sanity

/-- Every finite ordered set is totally ordered. -/
theorem le_total' (X : FinLinOrd) (a b : X) : a ≤ b ∨ b ≤ a :=
  le_total a b

/-- The empty ordered set is an object (the source of `µ(0)`). -/
theorem exists_isEmpty : ∃ X : FinLinOrd.{0}, IsEmpty X :=
  ⟨FinLinOrd.of (Fin 0), inferInstanceAs (IsEmpty (Fin 0))⟩

/-- `ℕ` is not a finite ordered set: no object is order-isomorphic to it. -/
theorem isEmpty_orderIso_nat (X : FinLinOrd.{0}) : IsEmpty (X ≃o ℕ) :=
  ⟨fun e => by
    have : Finite ℕ := Finite.of_equiv X e.toEquiv
    exact not_finite ℕ⟩

end FinLinOrd.Sanity

namespace AugmentedSimplexCategory.Sanity

/-- `µ(n)` is the only arrow from `n` into the one-element ordinal. -/
theorem eq_mu (x : AugmentedSimplexCategory) (f : x ⟶ _) : f = AugmentedSimplexCategory.mu x := by
  cases x with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of y => exact SimplexCategory.isTerminalZero.hom_ext (Y := y) f _

/-- `µ(1)` is the identity of the one-element ordinal. -/
theorem mu_one : AugmentedSimplexCategory.mu (WithInitial.of ⦋0⦌) = 𝟙 _ :=
  (eq_mu _ _).symm

end AugmentedSimplexCategory.Sanity

namespace StrandDiagram.Sanity

/-- Two strands merging into one dot (Kock's `µ(2)`). -/
def merge : StrandDiagram 2 1 := ⟨fun _ => 0⟩

/-- Two crossing strands. -/
def swap : StrandDiagram 2 2 := ⟨![1, 0]⟩

/-- Strands may merge into one dot in `Δ`: the merge is non-crossing. -/
theorem merge_isNonCrossing : merge.IsNonCrossing := by
  intro i j h
  obtain ⟨-, h2⟩ := h
  exact lt_irrefl (0 : Fin 1) h2

/-- Strands may not cross in `Δ`: the crossing is not non-crossing. -/
theorem not_swap_isNonCrossing : ¬ swap.IsNonCrossing :=
  fun h => h 0 1 (And.intro (by decide) (by decide))

/-- A strand diagram `D` is non-crossing if and only if its target map `D.target` is monotone. -/
theorem isNonCrossing_iff_monotone {n m : ℕ} (D : StrandDiagram n m) :
    D.IsNonCrossing ↔ Monotone D.target := by
  constructor
  · intro h i j hij
    rcases hij.lt_or_eq with hij | rfl
    · exact not_lt.1 fun h' => h i j (And.intro hij h')
    · exact le_rfl
  · intro h i j hc
    obtain ⟨hij, h'⟩ := hc
    exact absurd (h hij.le) (not_le.2 h')

/-- Side by side, two identity strands give the identity on two dots (the lower diagram's dots
are shifted below the upper one's). -/
theorem juxtapose_id_id : juxtapose (id 1) (id 1) = id 2 := by
  apply StrandDiagram.ext
  funext (i : Fin 2)
  fin_cases i <;> decide

end StrandDiagram.Sanity

namespace StrandCat.Sanity

/-- The crossing of two strands as an arrow of `Φ`. -/
def swapHom : StrandCat.mk 2 ⟶ StrandCat.mk 2 := StrandDiagram.Sanity.swap

/-- Crossings are arrows of `Φ`: the crossing composed with itself is the identity. -/
theorem swap_comp_swap : swapHom ≫ swapHom = 𝟙 _ := by
  apply StrandDiagram.ext
  funext (i : Fin 2)
  fin_cases i <;> rfl

/-- The empty column is initial in `Φ`: any two arrows out of it agree. -/
theorem hom_empty_subsingleton (Y : StrandCat) (f g : StrandCat.mk 0 ⟶ Y) : f = g := by
  apply StrandDiagram.ext
  funext i
  exact Fin.elim0 i

/-- There is no arrow from a one-dot column to the empty column. -/
theorem isEmpty_hom_one_empty : IsEmpty (StrandCat.mk 1 ⟶ StrandCat.mk 0) :=
  ⟨fun f => Fin.elim0 ((f : StrandDiagram 1 0).target 0)⟩

end StrandCat.Sanity

namespace CategoryTheory.NFoldSimplicialObject.Sanity

universe u v

/-- Every object of `C` is a 0-uple category internal to `C`. -/
theorem isInternalNUpleCategory_zero {C : Type u} [Category.{v} C] [HasLimits C]
    (X : NFoldSimplicialObject 0 C) : X.IsInternalNUpleCategory :=
  fun p => p.elim0

/-- Evaluation at the unique coordinate, `(Fin 1 → Δᵒᵖ) ≌ Δᵒᵖ`. -/
def evalZeroEquiv : (Fin 1 → SimplexCategoryᵒᵖ) ≌ SimplexCategoryᵒᵖ :=
  Equivalence.mk (Pi.eval (fun _ : Fin 1 => SimplexCategoryᵒᵖ) 0)
    (Functor.pi' fun _ => 𝟭 _)
    (NatIso.ofComponents
      (fun X => Pi.isoMk fun i => eqToIso (by rw [Fin.fin_one_eq_zero i]; rfl))
      (by
        intro X Y f
        funext i
        fin_cases i
        show f 0 ≫ eqToHom rfl = eqToHom rfl ≫ f 0
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]))
    (Iso.refl _)

/-- A 1-fold simplicial object is a simplicial object: one copy of `Δᵒᵖ`. -/
theorem nonempty_nFoldSimplicialObject_one_equiv (C : Type u) [Category.{v} C] :
    Nonempty (NFoldSimplicialObject 1 C ≌ SimplicialObject C) :=
  ⟨evalZeroEquiv.congrLeft⟩

/-- An (n + 1)-fold simplicial object is a simplicial object in n-fold simplicial objects: the
index category is `n + 1` copies of `Δᵒᵖ`, curried at the first. -/
theorem nonempty_nFoldSimplicialObject_succ_equiv (n : ℕ) (C : Type u) [Category.{v} C] :
    Nonempty (NFoldSimplicialObject (n + 1) C ≌
      SimplicialObject (NFoldSimplicialObject n C)) :=
  ⟨((Pi.equivalenceOfEquiv (fun _ : Fin (n + 1) => SimplexCategoryᵒᵖ)
      (finSuccEquiv n).symm).symm.trans
      (Pi.optionEquivalence fun _ => SimplexCategoryᵒᵖ)).congrLeft.trans
        Functor.currying.symm⟩

/-- The vertex components of the Segal map are the vertices of the spine. -/
theorem ι_segalMap_inl (X : SSet.{u}) (m : ℕ) (x : X _⦋m⦌) (i : Fin (m + 1)) :
    Multiequalizer.ι (X.spineIndex m) (Sum.inl i) (X.segalMap m x) =
      (X.spine m x).vertex i := by
  have h : X.segalMap m ≫ Multiequalizer.ι (X.spineIndex m) (Sum.inl i) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op := by
    rw [SimplicialObject.segalMap]
    exact Multiequalizer.lift_ι _ _ _ _ _
  exact ConcreteCategory.congr_hom h x

/-- The edge components of the Segal map are the arrows of the spine. -/
theorem ι_segalMap_inr (X : SSet.{u}) (m : ℕ) (x : X _⦋m⦌) (i : Fin m) :
    Multiequalizer.ι (X.spineIndex m) (Sum.inr i) (X.segalMap m x) =
      (X.spine m x).arrow i := by
  have h : X.segalMap m ≫ Multiequalizer.ι (X.spineIndex m) (Sum.inr i) =
      X.map (SimplexCategory.mkOfSucc i).op := by
    rw [SimplicialObject.segalMap]
    exact Multiequalizer.lift_ι _ _ _ _ _
  exact ConcreteCategory.congr_hom h x

/-- A strict Segal simplicial set (Mathlib's `SSet.StrictSegal`, spine map bijective)
has invertible Segal maps into the multiequalizer. -/
theorem isIso_segalMap_of_strictSegal {X : SSet.{u}} (sx : X.StrictSegal) (m : ℕ) :
    IsIso (X.segalMap m) := by
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => sx.spineInjective (SSet.Path.ext (funext fun i => ?_)
    (funext fun i => ?_)), fun z => ?_⟩
  · change (X.spine m x).vertex i = (X.spine m y).vertex i
    rw [← ι_segalMap_inl, ← ι_segalMap_inl, h]
  · change (X.spine m x).arrow i = (X.spine m y).arrow i
    rw [← ι_segalMap_inr, ← ι_segalMap_inr, h]
  · let p : X.Path m :=
      { vertex := fun i => Multiequalizer.ι (X.spineIndex m) (Sum.inl i) z
        arrow := fun i => Multiequalizer.ι (X.spineIndex m) (Sum.inr i) z
        arrow_src := fun i =>
          ConcreteCategory.congr_hom (Multiequalizer.condition (X.spineIndex m) (Sum.inl i)) z
        arrow_tgt := fun i =>
          ConcreteCategory.congr_hom (Multiequalizer.condition (X.spineIndex m) (Sum.inr i)) z }
    refine ⟨sx.spineToSimplex p, ?_⟩
    have key : TypeCat.ofHom (fun _ : PUnit.{u + 1} => X.segalMap m (sx.spineToSimplex p)) =
        TypeCat.ofHom (fun _ : PUnit.{u + 1} => z) :=
      Multiequalizer.hom_ext _ _ _ fun t => ConcreteCategory.hom_ext _ _ fun _ => by
        rcases t with i | i
        · exact (ι_segalMap_inl X m _ i).trans (by rw [sx.spine_spineToSimplex_apply]; rfl)
        · exact (ι_segalMap_inr X m _ i).trans (by rw [sx.spine_spineToSimplex_apply]; rfl)
    exact congrArg (fun f => f PUnit.unit) key

/-- The nerve of a small category `D` as a 1-fold simplicial set. -/
def nerve₁ (D : Type u) [SmallCategory D] : NFoldSimplicialObject 1 (Type u) :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ nerve D

/-- The nerve of a small category is an internal 1-uple category in `Type`: its Segal maps are
isomorphisms (Mathlib's `Nerve.strictSegal`). -/
theorem isInternalNUpleCategory_nerve (D : Type u) [SmallCategory D] :
    (nerve₁ D).IsInternalNUpleCategory := by
  intro p k m
  obtain rfl : p = 0 := Subsingleton.elim _ _
  exact isIso_segalMap_of_strictSegal (Nerve.strictSegal D) m

/-- `[m] ↦` Boolean functions on pairs of vertices of `[m]`, by restriction. -/
def pairNerve : SimplexCategoryᵒᵖ ⥤ Type where
  obj x := Fin (x.unop.len + 1) → Fin (x.unop.len + 1) → Bool
  map f := TypeCat.ofHom fun g i j => g (f.unop.toOrderHom i) (f.unop.toOrderHom j)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `pairNerve` as a 1-fold simplicial set. -/
def pairNerve₁ : NFoldSimplicialObject 1 Type :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ pairNerve

/-- The only simplicial direction of `pairNerve₁`. -/
abbrev pairY : SimplicialObject Type :=
  Functor.pi' (fun j => if j = (0 : Fin 1) then 𝟭 _ else (Functor.const _).obj (op ⦋0⦌)) ⋙
    pairNerve₁

/-- The constantly false 2-simplex. -/
def xFalse : Fin 3 → Fin 3 → Bool := fun _ _ => false

/-- The 2-simplex true only on the pair `(0, 2)`, which the spine does not see. -/
def xLong : Fin 3 → Fin 3 → Bool := fun i j => decide (i = 0 ∧ j = 2)

/-- `pairNerve₁` is not an internal 1-uple category: two distinct 2-simplices have the same spine,
so the Segal map in degree 2 is not injective. -/
theorem not_isInternalNUpleCategory_pairNerve : ¬ pairNerve₁.IsInternalNUpleCategory := by
  intro h
  have : IsIso (pairY.segalMap 2) := h 0 (fun _ => op ⦋0⦌) 2
  have hinj := (mono_iff_injective (pairY.segalMap 2)).1 inferInstance
  have key : TypeCat.ofHom (Y := pairY _⦋2⦌) (fun _ : PUnit => xFalse) ≫ pairY.segalMap 2 =
      TypeCat.ofHom (Y := pairY _⦋2⦌) (fun _ : PUnit => xLong) ≫ pairY.segalMap 2 := by
    refine Multiequalizer.hom_ext _ _ _ fun a => ?_
    simp only [Category.assoc, SimplicialObject.segalMap, Multiequalizer.lift_ι]
    rcases a with i | i
    · fin_cases i <;> refine ConcreteCategory.hom_ext _ _ fun _ => ?_ <;>
        (funext (v : Fin 1) (w : Fin 1); rfl)
    · fin_cases i <;> refine ConcreteCategory.hom_ext _ _ fun _ => ?_ <;>
        (funext (v : Fin 2) (w : Fin 2); fin_cases v <;> fin_cases w <;> rfl)
  have key' : pairY.segalMap 2 xFalse = pairY.segalMap 2 xLong :=
    congrArg (fun f : PUnit ⟶ pairY.segalTarget 2 => f PUnit.unit) key
  have heq : xFalse = xLong := hinj key'
  exact absurd (congrFun (congrFun heq 0) 2) (by decide)

end CategoryTheory.NFoldSimplicialObject.Sanity

namespace FinLinOrd.Sanity

/-- Kock's ordinal `3 = {0, 1, 2}` as a finite ordered set (§3.2.1: `n` denotes the ordered set
`{0, …, n − 1}`). -/
abbrev three : FinLinOrd := FinLinOrd.of (Fin 3)

/-- Kock's ordinal `2 = {0, 1}` as a finite ordered set. -/
abbrev two : FinLinOrd := FinLinOrd.of (Fin 2)

/-- The three-element ordered set has three elements. -/
theorem card_three : Nat.card three = 3 := Nat.card_fin 3

/-- The underlying function of an arrow of `FinOrd` (the arrows of the induced category
wrap the `LinOrd` arrows, which wrap order homomorphisms). -/
def toFun {X Y : FinLinOrd} (g : X ⟶ Y) : X → Y :=
  LinOrd.Hom.hom (InducedCategory.Hom.hom g)

/-- The order-preserving map `3 → 3` sending every element to `0`, as an arrow of
`FinOrd` (`µ(3)` followed by the inclusion of the bottom element). -/
def collapse : three ⟶ three :=
  InducedCategory.homMk (LinOrd.ofHom (OrderHom.const (Fin 3) 0))

/-- The order-preserving inclusion `2 → 3`, `i ↦ i`, as an arrow of `FinOrd` (Kock's
first ordinal-sum injection `m → m + n`, §3.2.1, for `m = 2`, `n = 1`). -/
def incl : two ⟶ three :=
  InducedCategory.homMk (LinOrd.ofHom (Fin.castLEOrderEmb (show 2 ≤ 3 by decide)).toOrderHom)

/-- `FinOrd` has a non-identity arrow: the collapse `3 → 3` is not the identity. -/
theorem collapse_ne_id : collapse ≠ 𝟙 three := fun h => by
  have h2 := congrArg (fun g : three ⟶ three => toFun g 2) h
  exact absurd h2 (by decide)

/-- Composing the inclusion `2 → 3` with the collapse sends everything to `0`. -/
theorem incl_comp_collapse_apply (i : Fin 2) : toFun (incl ≫ collapse) i = 0 := rfl

/-- The inclusion `2 → 3` is injective: `FinOrd` has an arrow between two distinct ordinals that
is injective on the underlying sets. -/
theorem incl_injective : Function.Injective (toFun incl) := by
  intro i j h
  exact (Fin.castLEOrderEmb (show 2 ≤ 3 by decide)).injective h

end FinLinOrd.Sanity

namespace StrandDiagram.Sanity

/-- Three strands into two dots: the first two strands merge into the top target dot, the third
goes to the bottom one (Kock's `µ(2) + id₁`, §3.2.2: the ordinal sum of the merge and one identity
strand). -/
def threeToTwo : StrandDiagram 3 2 := ⟨![0, 0, 1]⟩

/-- The `3 → 2` diagram is non-crossing, so it is an arrow of `Δ`. -/
theorem threeToTwo_isNonCrossing : threeToTwo.IsNonCrossing := by
  rw [isNonCrossing_iff_monotone]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)

/-- The `3 → 2` diagram merges its first two strands: it is not injective on dots. -/
theorem threeToTwo_target_zero_eq_one : threeToTwo.target 0 = threeToTwo.target 1 := rfl

/-- The `3 → 2` diagram is the ordinal sum of the merge and one identity strand. -/
theorem juxtapose_merge_id : juxtapose merge (id 1) = threeToTwo := by
  apply StrandDiagram.ext
  funext (i : Fin 3)
  fin_cases i <;> decide

/-- Joining the `3 → 2` diagram to the merge gives `µ(3)`, all three strands into one dot
(Kock §3.2.4: `µ(n)` is the unique arrow `n → 1`). -/
theorem threeToTwo_comp_merge : threeToTwo.comp merge = ⟨fun _ => 0⟩ :=
  StrandDiagram.ext (funext fun _ => rfl)

/-- The merge is not injective on dots (unlike the crossing, which is a bijection). -/
theorem merge_target_zero_eq_one : merge.target 0 = merge.target 1 := rfl

end StrandDiagram.Sanity

namespace StrandCat.Sanity

/-- The column of two dots, an object of the strand calculus for `Φ` (Kock §3.2.8). -/
abbrev twoDots : StrandCat := ⟨2⟩

/-- The column of one dot. -/
abbrev oneDot : StrandCat := ⟨1⟩

/-- The two-dot column is not the one-dot column: `Φ` has at least two objects. -/
theorem twoDots_ne_oneDot : twoDots ≠ oneDot := fun h => by
  have h2 := congrArg StrandCat.len h
  exact absurd h2 (by decide)

/-- The merge `µ(2)` as an arrow `2 → 1` of `Φ`. -/
def mergeHom : twoDots ⟶ oneDot := StrandDiagram.Sanity.merge

/-- The face `1 → 2`: one strand, ending at the bottom dot of the two-dot column. -/
def faceHom : oneDot ⟶ twoDots := ⟨fun _ => 1⟩

/-- `merge ≫ face` sends both strands to the bottom dot. -/
theorem mergeHom_comp_faceHom_target (i : Fin 2) :
    (mergeHom ≫ faceHom : StrandDiagram 2 2).target i = 1 := rfl

/-- `merge ≫ face` is a non-identity endomorphism of the two-dot column. -/
theorem mergeHom_comp_faceHom_ne_id : mergeHom ≫ faceHom ≠ 𝟙 twoDots := fun h => by
  have h2 := congrArg (fun D : twoDots ⟶ twoDots => (D : StrandDiagram 2 2).target 0) h
  exact absurd h2 (by decide)

/-- The face is non-crossing (a single strand cannot cross). -/
theorem faceHom_nonCrossing : StrandCat.nonCrossing faceHom :=
  fun i j h => absurd h.1 (not_lt.2 (Subsingleton.elim j i).le)

/-- `merge ≫ face` is an arrow of the strand calculus for `Δ` as well: it is non-crossing. -/
theorem mergeHom_comp_faceHom_nonCrossing : StrandCat.nonCrossing (mergeHom ≫ faceHom) :=
  StrandCat.nonCrossing.comp_mem mergeHom faceHom StrandDiagram.Sanity.merge_isNonCrossing
    faceHom_nonCrossing

end StrandCat.Sanity

namespace StrandCat.Sanity

/-- `Φ` contains the empty column (Kock's `0`, the empty finite set), and it is initial: every
hom-set out of it is a subsingleton. Catches a strand calculus whose columns must be nonempty
(`Φ` without `0`, where no column has zero dots and the one-dot column is not initial).
Catalogue: qt-con-graphical-description-of. -/
theorem exists_len_eq_zero_and_subsingleton_hom :
    ∃ X : StrandCat, (X.len : ℕ) = 0 ∧ ∀ Y : StrandCat, Subsingleton (X ⟶ Y) :=
  ⟨⟨0⟩, rfl, fun Y => ⟨hom_empty_subsingleton Y⟩⟩

end StrandCat.Sanity
