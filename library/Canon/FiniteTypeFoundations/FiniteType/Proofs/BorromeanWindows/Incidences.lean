/-
The linking of words in which three arcs hook strands, and relations read from exact sums.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Insertion
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairCalculus

/-!
# Inserted windows and relations among brackets

The hooks on three strands are a word of slabs, so the classes of hooked words have their linking
by evaluation.  An exact sum of composites with juxtaposed differences gives the relation among
the brackets of all classes with the same linkings.

## Main definitions

* `FiniteTypeFoundations.hookSlabs`: the word of three hooks on three strands.
* `FiniteTypeFoundations.ReadsWordLinking`, `ReadsIncidences`: a word reads given linkings.

## Main results

* `FiniteTypeFoundations.hooks_pt`, `FiniteTypeFoundations.WordPresentation.exists_incidences`.
* `FiniteTypeFoundations.LinkingCalculus.pairBracket_relation`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Matrix
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- A hook of an arc which starts right of the strands `l` on the strand of sign `s` after
it, upward unless said. -/
def hookBandSlabs (l r : List Bool) (s : Bool := true) : List (Slab RibbonCat.sig) :=
  [⟨l ++ [true], .box (false, false, s), r⟩, ⟨l ++ [true], .box (false, s, false), r⟩,
    ⟨l, .cap false, [s] ++ r⟩]

/-- Three strands of the signs `s`, `t`, `u` reversed by crossings of the sign `p`. -/
def reverseSlabs (p : Bool) (l r : List Bool) (s t u : Bool) : List (Slab RibbonCat.sig) :=
  [⟨l ++ [s], .box (p, t, u), r⟩, ⟨l, .box (p, s, u), [t] ++ r⟩,
    ⟨l ++ [u], .box (p, s, t), r⟩]

/-- Three hooks on three strands of the signs `s`, `t`, `u`, upward unless said. -/
def hookSlabs (l r : List Bool) (s t u : Bool := true) : List (Slab RibbonCat.sig) :=
  reverseSlabs true (l ++ pairSigns 3) r s t u ++
    hookBandSlabs (l ++ [true, false, true, false]) ([t, s] ++ r) u ++
    RibbonCat.braidSlabs (l ++ [true, false]) [true, false] [u] ([t, s] ++ r) ++
    hookBandSlabs (l ++ [true, false, u]) ([s] ++ r) t ++
    RibbonCat.braidSlabs l [true, false] [u, t] ([s] ++ r) ++
    hookBandSlabs (l ++ [u, t]) r s ++ reverseSlabs false l r u t s

theorem isPath_hookSlabs (s t u : Bool) :
    IsPath (pairSigns 3 ++ [s, t, u]) (hookSlabs [] [] s t u) [s, t, u] := by
  repeat' first | rfl | constructor

/-- The inverse of a crossing of one strand over two. -/
theorem braiding_inv_pt_tensor (s t u : Bool) :
    (β_ (pt s) (pt t ⊗ pt u)).inv = (α_ _ _ _).hom ≫ pt t ◁ (X s u).inv ≫ (α_ _ _ _).inv ≫
      (X s t).inv ▷ pt u ≫ (α_ _ _ _).hom := by
  rw [BraidedCategory.braiding_tensor_right_inv, braiding_pt_pt, braiding_pt_pt]

/-- **The hooks on three strands are the word.** -/
theorem hooks_pt (s t u : Bool) :
    hooks (pt s) (pt t) (pt u) = ofWord _ (isPath_hookSlabs s t u) := by
  simp only [hooks, hookSlot, reverseBands, reverseBandsInv, hookBands, hookBand, clasp,
    braiding_inv_pt_tensor, braiding_pt_pt]
  rfl

/-- Crossings, each given by its place and sign, among `N` strands of one sign with the strands
`l` on their left and `r` on their right. -/
def upwardCrossings (N : ℕ) (l r : List Bool) (w : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  w.map fun c => ⟨l ++ List.replicate c.1 true, .box (c.2, true, true),
    List.replicate (N - 2 - c.1) true ++ r⟩

/-- The crossings of a window: the commutator of the double crossings at two neighbouring
places. -/
def windowCrossings (i : ℕ) : List (ℕ × Bool) :=
  [(i, true), (i, true), (i + 1, true), (i + 1, true), (i, false), (i, false), (i + 1, false),
    (i + 1, false)]

/-- Whether slabs are a path is decidable. -/
instance decidableIsPath : ∀ (X : List Bool) (W : List (Slab RibbonCat.sig)) (Y : List Bool),
    Decidable (IsPath X W Y)
  | X, [], Y => decEq X Y
  | X, s :: W, Y => @instDecidableAnd _ _ (decEq X s.src) (decidableIsPath s.tgt W Y)

/-- The crossings of two labels are among those of the first. -/
theorem labelWeight_filter {κ : Type*} [DecidableEq κ] (u v : κ) (acc : List (ℤ × κ × κ)) :
    labelWeight u v (acc.filter fun c => c.2.1 = u ∨ c.2.2 = u) = labelWeight u v acc := by
  induction acc with
  | nil => rfl
  | cons c acc ih =>
    simp only [labelWeight, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, ih]
    · rw [ih, labelPair, if_neg (by simp only [decide_eq_true_eq] at h; tauto), mul_zero, zero_add]

/-- The word `W` from `m` to `n` arcs reads, with the labels `new` for the cups, the linkings
`A` of top arcs with bottom arcs and `B` of bottom arcs with each other.  The crossings of two
labels are counted among those of the first, which makes the evaluation short. -/
def ReadsWordLinking (W : List (Slab RibbonCat.sig)) (n m : ℕ) (new : List (ArcIndex n m))
    (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (readWord W ((List.finRange m).flatMap fun i => [Sum.inr i, Sum.inr i]) new).map
      (fun x => (x.1, x.2.1)) =
      some ((List.finRange n).flatMap fun i => [(Sum.inl i : ArcIndex n m), Sum.inl i], []) ∧
    new.Perm ((List.finRange n).map Sum.inl) ∧
      ∀ u v : ArcIndex n m,
        labelWeight u v
            (((readWord W ((List.finRange m).flatMap fun i => [Sum.inr i, Sum.inr i]) new).elim []
              fun x => x.2.2).filter fun c => c.2.1 = u ∨ c.2.2 = u) =
          (if u = v then 1 else 2) * fromBlocks 0 A Aᵀ B u v

instance (W : List (Slab RibbonCat.sig)) (n m : ℕ) (new : List (ArcIndex n m))
    (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin m) ℤ) :
    Decidable (ReadsWordLinking W n m new A B) := by
  unfold ReadsWordLinking; infer_instance

/-- The word `W` from `m` to `n` arcs reads the incidences `l` of top arcs with bottom arcs and
`q` of bottom arcs with each other. -/
abbrev ReadsIncidences (W : List (Slab RibbonCat.sig)) (n m : ℕ) (new : List (ArcIndex n m))
    (l q : List (ℕ × ℕ)) : Prop :=
  ReadsWordLinking W n m new (incidenceMatrix n m l) (incidenceMatrix m m q)

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

/-- **A word which reads linkings presents a class with them.** -/
theorem WordPresentation.exists_linking (hW : WordPresentation Pres) {n m : ℕ}
    {φ : ofList (pairSigns m) ⟶ ofList (pairSigns n)} (W : List (Slab RibbonCat.sig))
    {h : IsPath (pairSigns m) W (pairSigns n)} (e : φ = ofWord W h) {new : List (ArcIndex n m)}
    {A : Matrix (Fin n) (Fin m) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hr : ReadsWordLinking W n m new A B) :
    ∃ x, Pres φ x ∧ x.HasLinking (fromBlocks 0 A Aᵀ B) := by
  obtain ⟨h1, hnew, h2⟩ := hr
  obtain ⟨⟨top, rest, acc⟩, hread, hx⟩ := Option.map_eq_some_iff.1 h1
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  simp only [hread, labelWeight_filter] at h2
  exact e ▸ hW.linking W h hread hnew h2

/-- **A word which reads incidences presents a class with them.** -/
theorem WordPresentation.exists_incidences (hW : WordPresentation Pres) {n m : ℕ}
    {φ : ofList (pairSigns m) ⟶ ofList (pairSigns n)} (W : List (Slab RibbonCat.sig))
    {h : IsPath (pairSigns m) W (pairSigns n)} (e : φ = ofWord W h) {new : List (ArcIndex n m)}
    {l q : List (ℕ × ℕ)} (hr : ReadsIncidences W n m new l q) :
    ∃ x, Pres φ x ∧ x.HasIncidences l q :=
  hW.exists_linking W e hr

/-- Combinations of composites in the next step give brackets in the next step. -/
theorem LinkingCalculus.sum_pairBracket_mem (hL : LinkingCalculus) {E B : LagrangianClass 3 0}
    (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
      pairBracket E B M₀ R ∈ yFiltration M₀ k) {g f k : ℕ} {ι : Type} [Fintype ι] (r : ι → ℚ)
    (R : ι → LagrangianClass g (f + 3 * k))
    (hmem : ∑ i, r i • compL (classVec (R i)) (pairPower E B f k) ∈
      pairFiltration E B g f (k + 1)) (M₀ : LagrangianClass g f) :
    ∑ i, r i • pairBracket E B M₀ (R i) ∈ yFiltration M₀ (k + 1) := by
  have h := hL.toYClass_mem_yFiltration (M₀ := M₀) (fun R' => hbr M₀ R') hmem
  simpa only [map_sum, map_smul, hL.toYClass_compL_pairPower] using h

/-- **An exact sum of composites with juxtaposed differences is a relation among brackets** of
all classes with the same incidences. -/
theorem LinkingCalculus.pairBracket_relation (hL : LinkingCalculus)
    (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)
    {E B : LagrangianClass 3 0} (hfac : FiltrationFactors E B)
    (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
      pairBracket E B M₀ R ∈ yFiltration M₀ k) {g f k : ℕ} {ι : Type} [Fintype ι] (r : ι → ℚ)
    {l q : ι → List (ℕ × ℕ)} {R x : ι → LagrangianClass g (f + 3 * k)}
    (hR : ∀ i, (R i).HasIncidences (l i) (q i)) (hx : ∀ i, (x i).HasIncidences (l i) (q i))
    (hsum : ∑ i, r i • compL (classVec (x i)) (pairPower E B f k) = 0)
    (M₀ : LagrangianClass g f) :
    ∑ i, r i • pairBracket E B M₀ (R i) ∈ yFiltration M₀ (k + 1) := by
  have hmem : ∑ i, r i • (compL (classVec (R i)) (pairPower E B f k) -
      compL (classVec (x i)) (pairPower E B f k)) ∈ pairFiltration E B g f (k + 1) :=
    Submodule.sum_smul_mem _ r fun i _ => hL.compL_sub_mem hunit hfac (hR i) (hx i)
  simp only [smul_sub, Finset.sum_sub_distrib, hsum, sub_zero] at hmem
  exact hL.sum_pairBracket_mem hbr r R hmem M₀

end FiniteTypeFoundations

end
