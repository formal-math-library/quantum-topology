/-
2-representations of categorified quantum `sl_m` of skew Howe type on `sl_2` foams.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.FoamCategories.Sl2.QuantumSl
import Canon.KacMoody.CompletedShift
import Canon.KacMoody.DividedPower.Letter
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Skew Howe 2-representations on `sl_2` foams

A weight `λ` of `sl_m` and a number `N` determine at most one sequence of labels `0`, `1`, `2`
with sum `N` and differences `λ`. A skew Howe 2-representation sends `λ` to this sequence, or to
the zero object, and a divided power `E_i^(r)` or `F_i^(r)` to the ladder with one rung labelled
`r`.

* `FoamCat.Sl2.ofWeight N lam`: the sequence of labels of a weight.
* `FoamCat.Sl2.Foam.obj`, `FoamCat.Sl2.Foam.web`: the objects and the shifted ladders.
* `FoamCat.Sl2.UdotSl.obj`, `FoamCat.Sl2.UdotSl.dividedPower`: the weights and the divided powers.
* `FoamCat.Sl2.generatorFoam front N g`: the foam of a generating diagram.
* `FoamCat.Sl2.diagramFoam front y`: the foams of all diagrams.
* `FoamCat.Sl2.HasFoamationValues front N Φ`: the values of `Φ` on 2-morphisms.
* `FoamCat.Sl2.IsSkewHowe front N Φ`: `Φ` is a 2-representation of skew Howe type.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A sequence of labels has the sum `N` and the differences `ℓ_j - ℓ_{j+1} = λ_j`. -/
def HasWeight (N : ℕ) (lam : Fin (m - 1) → ℤ) (ℓ : Labels m) : Prop :=
  ∑ j, (ℓ j : ℕ) = N ∧ ∀ i : Fin (m - 1), Step.gap ((1, i) : Step m) ℓ = lam i

/-- A sequence of labels is determined by its sum and its differences. -/
theorem HasWeight.unique {N : ℕ} {lam : Fin (m - 1) → ℤ} {ℓ ℓ' : Labels m}
    (h : HasWeight N lam ℓ) (h' : HasWeight N lam ℓ') : ℓ = ℓ' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact funext fun j => j.elim0
  let j₀ : Fin m := ⟨0, hm⟩
  have key : ∀ (k : ℕ) (hk : k < m), (ℓ ⟨k, hk⟩ : ℤ) - ℓ' ⟨k, hk⟩ = (ℓ j₀ : ℤ) - ℓ' j₀ := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have e := (h.2 ⟨k, by omega⟩).trans (h'.2 ⟨k, by omega⟩).symm
      simp only [Step.gap, Step.left, Step.right] at e
      have := ih (by omega)
      omega
  have hs : (∑ j, ((ℓ j : ℤ) - ℓ' j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have := h.1.trans h'.1.symm
    exact sub_eq_zero.2 (by exact_mod_cast this)
  rw [Finset.sum_congr rfl fun (j : Fin m) _ => key j j.isLt, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  have h0 : (ℓ j₀ : ℤ) - ℓ' j₀ = 0 :=
    (mul_eq_zero.1 hs).resolve_left (by exact_mod_cast hm.ne')
  exact funext fun j => Fin.ext (by have := key j j.isLt; simp only [Fin.eta] at this; omega)

open Classical in
/-- The sequence of labels of a weight `λ` for the sum `N`: the unique `ℓ` with sum `N` and
`ℓ_j - ℓ_{j+1} = λ_j` for all `j`, and the zero object `none` if there is none.

Convention: the differences are taken from left to right, `λ_j = ℓ_j - ℓ_{j+1}`, the mirror image of the numbering in the source. -/
def ofWeight (N : ℕ) (lam : Fin (m - 1) → ℤ) : Option (Labels m) :=
  if h : ∃! ℓ, HasWeight N lam ℓ then some h.choose else none

/-- `ofWeight` finds the sequence of labels of a weight. -/
theorem ofWeight_eq_some_iff {N : ℕ} {lam : Fin (m - 1) → ℤ} {ℓ : Labels m} :
    ofWeight N lam = some ℓ ↔ HasWeight N lam ℓ := by
  unfold ofWeight
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec.1,
      fun e => congrArg some (h.choose_spec.1.unique e)⟩
  · exact ⟨fun e => by simp at e, fun e => absurd ⟨ℓ, e, fun _ e' => e'.unique e⟩ h⟩

variable (m) in
/-- The object of `Foam m` of a sequence of labels, or the zero object for `none`. -/
abbrev Foam.obj (x : Option (Labels m)) : Foam m := (⟨PresentedBicategory.mk x⟩ : Shifted _)

variable (m) in
/-- The object of `FoamZero m` of a sequence of labels, or the zero object for `none`. Every object
is this for exactly one value, and `none` is a zero object: every 1-morphism to it or from it is
zero (`FoamCat.Sl2.FoamZero.obj_bijective_isZero`). No other object is a zero object:
`FoamCat.Sl2.FoamZero.isZero_id_obj_iff`.

See more: lqr-khovanov-homology-skew p.49 -/
abbrev FoamZero.obj (x : Option (Labels m)) : FoamZero m :=
  (⟨PresentedBicategory.mk x⟩ : Shifted _)

/-- The ladder of a list of rungs with the shift `t`, as a 1-morphism of `Foam m`. -/
def Foam.web (w : List (Rung m)) (t : ℤ) {x y : Option (Labels m)}
    (h : wordAct Rung.act w x = y) : Foam.obj m x ⟶ Foam.obj m y :=
  (Mat_.embedding _).obj
    (Shifted.shift (homMk w h : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y) t)

/-- The ladder of a list of rungs with the shift `t`, as a 1-morphism of `FoamZero m`. The morphisms
between two of them are the combinations of foams of the degree of the shifts, modulo the relations
(`FoamCat.Sl2.exists_webHom`, `FoamCat.Sl2.webHom_eq_iff`). Every 1-morphism is a finite formal sum
of these (`FoamCat.Sl2.FoamZero.exists_iso_biproduct_web`).

See more: lqr-khovanov-homology-skew p.49
Convention: `W{t}` is `q^{-t} W`; the rungs are listed top first. -/
def FoamZero.web (w : List (Rung m)) (t : ℤ) {x y : Option (Labels m)}
    (h : wordAct Rung.act w x = y) : FoamZero.obj m x ⟶ FoamZero.obj m y :=
  (Mat_.embedding _).obj
    (Shifted.shift (homMk w h : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y) t)

/-- The translation `x ↦ x{t}` of the 1-morphisms of `Foam m`. -/
def Foam.shift (a b : Foam m) (t : ℤ) : (a ⟶ b) ⥤ (a ⟶ b) :=
  (Shifted.translation (FormalSums.as (C := Shifted (FoamDiagrams m)) a)
    (FormalSums.as (C := Shifted (FoamDiagrams m)) b) t).mapMat_

variable (m) in
/-- The weight `λ` as an object under the formal sums and idempotents of `U̇_Q(sl_m)`. -/
abbrev SlDiagrams.weightObj (lam : Fin (m - 1) → ℤ) : Shifted (SlDiagrams ℤ m) :=
  Shifted.mk (KacMoody.U.obj ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) lam)

variable (m) in
/-- The weight `λ` as an object of `U̇_Q(sl_m)`. -/
abbrev UdotSl.obj (lam : Fin (m - 1) → ℤ) : UdotSl ℤ m := SlDiagrams.weightObj m lam

/-- The weight `λ` that an object of `U_Q(sl_m)` is. The objects are the weights, each one once
(`FoamCat.Sl2.existsUnique_weightOf_eq`), and a word of `E_i` and `F_i` leads from one weight to
another by the roots of its letters (`FoamCat.Sl2.wordAct_weightOf`).

See more: lqr-khovanov-homology-skew p.33 -/
def weightOf (a : CategorifiedSl ℤ m) : Fin (m - 1) → ℤ :=
  (FormalSums.as (C := Shifted (SlDiagrams ℤ m)) a).as.1

/-- The divided powers of a signed sequence in `U̇_Q(sl_m)`; for one letter `(1, i, r)` it is
`E_i^(r) 1_λ`, for `(-1, i, r)` it is `F_i^(r) 1_λ`. -/
def UdotSl.dividedPower (s : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin (m - 1) → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) s = mu) :
    UdotSl.obj m lam ⟶ UdotSl.obj m mu :=
  KacMoody.U.dividedPower ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m)
    (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun i => by simp [slQ]) slQ_isWeightedHomogeneous
    s lam mu hw

/-- The shift `x ↦ x{t}` of the 1-morphisms of `U̇_Q(sl_m)`. -/
def UdotSl.shift (lam mu : Fin (m - 1) → ℤ) (t : ℤ) :
    (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ (UdotSl.obj m lam ⟶ UdotSl.obj m mu) :=
  (Idempotents.functorExtension₂ _ _).obj
    (Shifted.translation (UdotSl.obj m lam : Shifted (SlDiagrams ℤ m)) (UdotSl.obj m mu) t).mapMat_

/-- The functor between categories of 1-morphisms given by equalities of their objects. -/
def homCongr {B : Type*} [Bicategory B] {a a' b b' : B} (ha : a = a') (hb : b = b') :
    (a ⟶ b) ⥤ (a' ⟶ b') := by
  subst ha hb
  exact 𝟭 _

/-- The functor on 1-morphisms from `λ` to `μ` of a pseudofunctor that sends every weight to a
sequence of labels. -/
def homImage {x : (Fin (m - 1) → ℤ) → Option (Labels m)} (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m))
    (h : ∀ lam, Φ.obj (UdotSl.obj m lam) = Foam.obj m (x lam)) (lam mu : Fin (m - 1) → ℤ) :
    (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ (Foam.obj m (x lam) ⟶ Foam.obj m (x mu)) :=
  Φ.mapFunctor _ _ ⋙ homCongr (h lam) (h mu)

/-- The labels of an object of `Foam m`, `none` for the zero object. -/
def Foam.labelsOf (a : Foam m) : Option (Labels m) :=
  (FormalSums.as (C := Shifted (FoamDiagrams m)) a).as.as

open Classical in
/-- The class of a combination of foams between two ladders, modulo the isotopy and local
relations, and `0` if it is not a combination of foams between these ladders. Every 2-morphism
between the ladders is such a class (`FoamCat.Sl2.FoamDiagrams.exists_eq_foam`). Two combinations
have the same class exactly when they differ by isotopies and local relations
(`FoamCat.Sl2.FoamDiagrams.foam_eq_foam_iff`). For combinations of one degree this is so exactly
when their surfaces in space evaluate alike however they are closed off:
`FoamCat.Sl2.FoamDiagrams.foam_eq_foam_iff_surfaceValues`.

See more: lqr-khovanov-homology-skew p.49
Convention: all degrees, one entry of a matrix; coefficients in `ℤ`, the parameter free; a foam is a list of elementary pieces, read from the bottom, and `0` outside the combinations between `f` and `g` is a default. -/
def FoamDiagrams.foam {a b : FoamDiagrams m} (f g : a ⟶ b) (ρ : Cell m) : f ⟶ g :=
  if h : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1 then cell f g ρ h else 0

open Classical in
/-- The ladder `w{t}` between two objects of `Foam m`, or the empty sum if `w` does not lead
from the labels of the first to those of the second or meets the zero object. -/
def Foam.ladderSum (a b : Foam m) (w : List (Rung m)) (t : ℤ) : a ⟶ b :=
  (if h : wordAct Rung.act w (Foam.labelsOf a) = Foam.labelsOf b ∧ Foam.labelsOf b ≠ none then
    ⟨PUnit, fun _ => Shifted.Hom.mk (homMk w h.1) t⟩
  else ⟨PEmpty, PEmpty.elim⟩ :
    Mat_ (Shifted.Hom (B := FoamDiagrams m) (FormalSums.as a) (FormalSums.as b)))

open Classical in
/-- The matrix between two formal sums of shifted 1-morphisms all of whose entries are the classes
`φ f g γ` of one combination `γ` of diagrams, and `0` where these have not the degree required. -/
def sumMatrix {B C : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : Shifted B} (φ : ∀ f g : a.as ⟶ b.as, C → (f ⟶ g)) (γ : C)
    (F G : Mat_ (Shifted.Hom a b)) : F ⟶ G := fun p q =>
  if h : φ (F.X p).1 (G.X q).1 γ ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2) then ⟨_, h⟩
  else 0

/-- The matrix of foams given by the combination `ρ`. -/
def Foam.matrix {a b : Foam m} (ρ : Cell m) (F G : a ⟶ b) : F ⟶ G :=
  sumMatrix (B := FoamDiagrams m) FoamDiagrams.foam ρ F G

/-- The generating diagrams of categorified quantum `sl_m`. -/
abbrev SlGen (m : ℕ) : Type :=
  KacMoody.Gen (Fin (m - 1)) (Fin (m - 1) → ℤ) (KacMoody.LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ))

/-- The combinations of diagrams of categorified quantum `sl_m`. -/
abbrev SlCell (m : ℕ) : Type := PreCell ℤ (KacMoody.Letter (Fin (m - 1))) (SlGen m)

/-- The 2-morphism that a combination of diagrams gives between two unshifted words in the graded
group of 2-morphisms of every degree of `U_Q(sl_m)`: its class modulo the relations, and `0` if it
is not a combination of diagrams between these words. Every 2-morphism between words is of this
form, and two combinations give the same one exactly when they differ by the relations
(`FoamCat.Sl2.SlDiagrams.exists_linearMap_diagram`). Between `x{s}` and `y{t}` the 2-morphisms are
those of degree `s - t` among these, and `UdotSl.diagram` takes this part.

See more: lqr-khovanov-homology-skew p.39
See more: khovanov-lauda-iii p.20
See more: khovanov-lauda-iii p.26
Convention: all degrees at once, `HOM(x, y)` of KL p.26; shifts, sums, degree `s - t` enter in `UdotSl.diagram`; degree-zero bubbles are `slBubble^±1` (p. 39's footnote), `t_ij = -t_ji` for neighbours (KL Remark 3.2); over `ℤ`; layers read bottom first; `0` outside the combinations from `f` to `g` is a default. -/
def SlDiagrams.diagram {a b : SlDiagrams ℤ m} (f g : a ⟶ b) (γ : SlCell m) : f ⟶ g :=
  KacMoody.Presented.cellOf f g γ

/-- The matrix of diagrams given by the combination `γ`. -/
def SlDiagrams.matrix {a b : CategorifiedSl ℤ m} (γ : SlCell m) (F G : a ⟶ b) : F ⟶ G :=
  sumMatrix (B := SlDiagrams ℤ m) SlDiagrams.diagram γ F G

/-- The 1-morphism `w 1_λ{t}` of `U̇_Q(sl_m)` of a word `w` in `E_i` and `F_i`, with the identity
as its idempotent. The 2-morphisms from `x 1_λ{s}` to `y 1_λ{t}` are the combinations of diagrams of
degree `s - t` modulo the relations (`FoamCat.Sl2.UdotSl.exists_eq_diagram`,
`FoamCat.Sl2.UdotSl.diagram_eq_diagram_iff`).

See more: lqr-khovanov-homology-skew p.39
See more: khovanov-lauda-iii p.20
Convention: the last letter acts first; `{t}` here is LQR's `{-t}`, a renaming: a diagram from `{s}` to `{t}` has degree `s - t`, the rule of KL p. 20, so from LQR's `{a}` to `{b}` degree `b - a`, and `E^(2)` is cut out of `E²{-1}` here, LQR's `E²{1}` (p. 45). -/
def UdotSl.word (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ) :
    UdotSl.obj m lam ⟶ UdotSl.obj m mu :=
  (Idempotents.toKaroubi _).obj (Shifted.oneSum (Shifted.Hom.mk (homMk w hw) t))

/-- The 2-morphism of `U̇_Q(sl_m)` that a combination of diagrams gives between two 1-morphisms,
cut down to their idempotents. -/
def UdotSl.diagram {a b : UdotSl ℤ m} (γ : SlCell m) (F G : a ⟶ b) : F ⟶ G where
  f := F.p ≫ SlDiagrams.matrix γ F.X G.X ≫ G.p
  comm := by simp [Idempotents.Karoubi.idem, Idempotents.Karoubi.idem_assoc]

/-- The node with the number `i`, counted from the front or from the back. -/
def nodeFrom (front : Bool) (i : Fin (m - 1)) : Fin (m - 1) := bif front then i.rev else i

/-- A weight whose nodes are counted from the front or from the back, as `ofWeight` reads it. -/
abbrev weightFrom : Bool → (Fin (m - 1) → ℤ) → Fin (m - 1) → ℤ
  | true, lam => lam ∘ Fin.rev
  | false, lam => lam

/-- The foam that Lauda, Queffelec and Rose draw for a generating diagram whose right region has the
labels `y`, the nodes and uprights being numbered from the front, as they do, or from the back. With
`a` the label of the upright from which `E_i` takes, their `a_i`,

* the dot on `E_i` goes to the dot on its rung,
* the crossing of `E_i` with itself to the foam that joins the two rungs and parts them again, and
  a crossing of different colours to the exchange of the rungs,
* the cup `1 ⇒ F_i E_i` to `(-1)^(a + 1)` times the creation of the two rungs, and the cap
  `E_i F_i ⇒ 1` to `(-1)^a` times their annihilation,
* the cup `1 ⇒ E_i F_i` to the creation of the two rungs and the cap `F_i E_i ⇒ 1` to their
  annihilation.

Where an upright would need a label outside `0`, `1`, `2` the foam is `0`. -/
def drawnFoam (front : Bool) : SlGen m → Option (Labels m) → Cell m
  | Sum.inl (i, _), y => foamCell y [] (.rungDot (1, nodeFrom front i)) []
  | Sum.inr (Sum.inl (i, j, _)), y =>
    (if i = j then -1 else 1 : ℤ) • pass y [] (1, nodeFrom front i) (1, nodeFrom front j) []
  | Sum.inr (Sum.inr (Sum.inl (i, _))), y =>
    (-1 : ℤ) ^ (y.elim 0 (fun ℓ => (ℓ (Step.right ((1, nodeFrom front i) : Step m)) : ℕ)) + 1) •
      foamCell y [] (.create (-1, nodeFrom front i)) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _)))), y =>
    (-1 : ℤ) ^ y.elim 0 (fun ℓ => (ℓ (Step.right ((1, nodeFrom front i) : Step m)) : ℕ)) •
      foamCell y [] (.annihilate (1, nodeFrom front i)) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _))))), y =>
    foamCell y [] (.create (1, nodeFrom front i)) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, _))))), y =>
    foamCell y [] (.annihilate (-1, nodeFrom front i)) []

/-- The value of the foamation with the sum of labels `N` on a generating diagram: the 2-morphism
given by the foam that is drawn for it, between the ladders `F` and `G` of the words below and above
the diagram. The foamation 2-functor takes the diagram to it
(`FoamCat.Sl2.foamation_map₂_generator`), and for both ways of numbering there is a 2-functor with
these values (`FurtherNotions.Foamation.exists_isSkewHowe`).

The diagram is the one of Lauda, Queffelec and Rose, whose bubbles of degree zero are `1`. It is
`sourceSign` times the diagram of the library with the same picture. On the library's own diagrams
the values therefore differ from these: the cups `1 ⇒ E_i F_i` and the caps `F_i E_i ⇒ 1` are scaled
by the value `c^±1` of the library's bubbles of degree zero. If the numbering is from the back, the
dots and the crossings of `E_i` with itself are negated too, and where `λ_i` is even these cups and
caps.

See more: lqr-khovanov-homology-skew p.65
Convention: `Φ₂` on one generating diagram; values only, the 2-functor itself is `foamation`. `front` numbers nodes and uprights as p. 63, otherwise both from the back; `merge` is minus the vertex; entry by entry, `0` unless the summands are the two ladders, with shifts apart by the degree. From the back is Queffelec–Rose p. 29. On the library's own diagrams the values are these times `sourceSign`: the bubbles `c^±1` (p. 39 footnote) at the cups into `E_i F_i` and the caps on `F_i E_i`, and from the back minus signs at dots and `ii`-crossings. -/
def generatorFoam (front : Bool) (N : ℕ) (g : SlGen m) {a b : Foam m} (F G : a ⟶ b) : F ⟶ G :=
  Foam.matrix (drawnFoam front g (ofWeight N (weightFrom front (g.reg KacMoody.leftReg)))) F G

/-- The sign between a generating diagram of Lauda, Queffelec and Rose and the one of the library
with the same picture. The bubbles of degree zero are `1` for them, so that the cups `1 ⇒ E_i F_i`
and the caps `F_i E_i ⇒ 1` are multiplied by `slBubble`. If the nodes are numbered from the back,
the scalars `t_{i,i+1} = 1` and `t_{i,i-1} = -1` change places: the dots, the crossings of `E_i`
with itself and, over the weights with `λ_i` even, these cups and caps are multiplied by `-1` as
well. -/
def sourceSign (front : Bool) : SlGen m → ℤˣ
  | Sum.inl _ => bif front then 1 else -1
  | Sum.inr (Sum.inl (i, j, _)) => if i = j then bif front then 1 else -1 else 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) =>
    (bif front then 1 else -1) ^ (lam i + 1) * slBubble ℤ m lam i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) =>
    (bif front then 1 else -1) ^ (lam i + 1) * slBubble ℤ m lam i

/-- The ladder of a word in `E_i` and `F_i`: a letter goes to its rung labelled `1`. -/
abbrev ladderOf (front : Bool) (w : List (KacMoody.Letter (Fin (m - 1)))) : List (Rung m) :=
  w.map fun l => .single (l.1, nodeFrom front l.2)

/-- The foam of a combination of diagrams whose right region has the labels `y`. A layer, one
generating diagram with words on its two sides, goes to the foam drawn for the diagram between the
ladders of these words; a composite of layers goes to the composite of their foams. Relations go to
relations (`FurtherNotions.Foamation.diagramFoam_mem_foamIdeal`) and degrees are kept
(`FurtherNotions.Foamation.diagramFoam_mem_deg`); shifts and sums are added in
`CategorifiedSl.foamation`. If `front` is false, nodes and uprights are numbered from the back. The
isomorphism with the 2-category of the source
(`FurtherTheory.LaudaQueffelecRose.completedFunctor_isIsomorphism`) takes each of its generating
diagrams to `sourceSign` times the one here, and this goes to the foam that the source draws for it:
`FurtherNotions.Foamation.diagramFoam_ofDiagrams`.

See more: lqr-khovanov-homology-skew p.65
See more: lqr-khovanov-homology-skew p.39
Convention: degree-zero bubbles are signs `slBubble` here, `1` in the source, an isomorphic 2-category (p. 39): hence `sourceSign` at cup `EF` and cap `FE`. `front` numbers as p. 63, else from the back, with other signs; `merge` is minus the vertex, so minus at `E_i E_i`; `Φ₂` before relations, shifts, sums. -/
def diagramFoam (front : Bool) (y : Option (Labels m)) : SlCell m →ₐ[ℤ] Cell m :=
  FreeAlgebra.lift ℤ fun l => (sourceSign front l.2.1 : ℤ) •
    whisk ℤ (ladderOf front l.1) (ladderOf front l.2.2)
      (drawnFoam front l.2.1 (wordAct Rung.act (ladderOf front l.2.2) y))

/-- The ladder of a word in `E_i` and `F_i`, shifted by `t`, between the images of the weights `λ`
and `μ`, or the empty sum if it is not a ladder between them. -/
abbrev imageLadder (front : Bool) (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m))
    (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ) (t : ℤ) :
    Φ.obj (UdotSl.obj m lam) ⟶ Φ.obj (UdotSl.obj m mu) :=
  Foam.ladderSum _ _ (ladderOf front w) t

/-- Isomorphisms of the images of all words in `E_i` and `F_i` with their ladders, for every shift.
-/
abbrev WordImages (front : Bool) (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)) : Type _ :=
  ∀ (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
    Φ.map (UdotSl.word w lam mu hw t) ≅ imageLadder front Φ w lam mu t

/-- Isomorphisms `ι` of the images of words with their ladders that are compatible with identities,
composition and shifts and with which each generating diagram goes to its foam:

* the empty word is the identity, as its ladder is,
* the composite of two words, whose shifts add up, is the word `v w`, and so are the ladders,
* a generating diagram between two shifted words goes to the foam that is drawn for it.

Every diagram is a composite of generating diagrams and words, so they determine the images of all
diagrams. -/
def WordImages.IsCoherent {front : Bool} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (ι : WordImages front Φ) (N : ℕ) : Prop :=
  (∀ lam, (ι [] lam lam rfl 0).inv ≫
      Φ.map₂ (UdotSl.diagram 1 (UdotSl.word [] lam lam rfl 0) (𝟙 (UdotSl.obj m lam))) ≫
        (Φ.mapId (UdotSl.obj m lam)).hom =
    Foam.matrix 1 (imageLadder front Φ [] lam lam 0) (𝟙 (Φ.obj (UdotSl.obj m lam)))) ∧
  (∀ w v lam mu nu (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
      (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ),
    (ι (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
        Φ.map₂ (UdotSl.diagram 1
          (UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
          (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t)) ≫
        (Φ.mapComp (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)).hom ≫
          (ι w lam mu hw s).hom ▷ Φ.map (UdotSl.word v mu nu hv t) ≫
            imageLadder front Φ w lam mu s ◁ (ι v mu nu hv t).hom =
      Foam.matrix 1 (imageLadder front Φ (v ++ w) lam nu (s + t))
        (imageLadder front Φ w lam mu s ≫ imageLadder front Φ v mu nu t)) ∧
  ∀ (g : SlGen m) (mu : Fin (m - 1) → ℤ)
      (hd : wordAct (KacMoody.act (slRoot m)) (g.dom KacMoody.leftDom)
        (g.reg KacMoody.leftReg) = mu)
      (hc : wordAct (KacMoody.act (slRoot m)) (g.cod KacMoody.leftCod)
        (g.reg KacMoody.leftReg) = mu) (s t : ℤ),
    s - t = g.deg (QuantumGroup.glCartan m) (slCoroot m)
        (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m)) →
    (ι (g.dom KacMoody.leftDom) (g.reg KacMoody.leftReg) mu hd s).inv ≫
        Φ.map₂ (UdotSl.diagram ((sourceSign front g : ℤ) • FreeAlgebra.ι ℤ ([], g, []))
          (UdotSl.word _ _ mu hd s) (UdotSl.word _ _ mu hc t)) ≫
        (ι (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg) mu hc t).hom =
      generatorFoam front N g _ _

/-- A 2-representation with the values of the foamation for the sum of labels `N`, the nodes and
uprights being numbered from the front or from the back. By
`FoamCat.Sl2.hasFoamationValues_iff_iconIsomorphic` these are exactly the 2-functors isomorphic to a
given one of them, such as the foamation itself. Two of them are equivalent
(`Supplements.SkewHowe.nonempty_equivalence_of_values`). This is a 2-functor `Φ` that

* sends a weight `λ` to its sequence of labels, with sum `N` and `a_{i+1} - a_i = λ_i` numbered from
  the front, `ℓ_i - ℓ_{i+1} = λ_i` numbered from the back, or to the zero object,
* is additive, so `ℤ`-linear, on 2-morphisms,
* through isomorphisms `ι` of the images of words with every shift with their ladders of rungs
  labelled `1` with the same shift, so that it is graded,
  compatible with identities and composition, sends each generating diagram to its foam
  `generatorFoam front N`. Every diagram is a composite of these and of words, so this determines
  the images of all diagrams.

See more: lqr-khovanov-homology-skew p.65
See more: lqr-khovanov-homology-skew p.63
Convention: `front` numbers nodes and uprights as p. 63; otherwise both from the back, `λ_i = ℓ_i - ℓ_{i+1}` (Queffelec–Rose p. 29); `sourceSign` turns the library's diagrams into those of p. 65. `Φ` lives on `U̇_Q`, to which a 2-functor on `U_Q` extends (p. 45); a word without a ladder has the empty sum. -/
structure HasFoamationValues (front : Bool) (N : ℕ) (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)) :
    Prop where
  /-- A weight goes to its sequence of labels. -/
  obj_eq : ∀ lam, Φ.obj (UdotSl.obj m lam) = Foam.obj m (ofWeight N (weightFrom front lam))
  /-- The maps on 2-morphisms are additive. -/
  map₂_add : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g),
    Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ
  /-- The images of words are their ladders and those of the generating diagrams their foams. -/
  images : ∃ ι : WordImages front Φ, ι.IsCoherent N

/-- The foam that joins the rungs labelled `1` of `E_i^r` to the rung of `E_i^(r)`: nothing for
`r = 1`, the merging of the two rungs for `r = 2`. The right region has the labels `y`. -/
def joinFoam (y : Option (Labels m)) : Rung m → Cell m
  | .single _ => 1
  | .double a => foamCell y [] (.merge a) []

/-- A 2-representation of skew Howe type of `U̇_Q(sl_m)` on `sl_2` foams with the sum of labels
`N`, nodes and uprights being numbered from the front or from the back: a 2-functor that

* is `ℤ`-linear and sends weights to their sequences of labels, words in `E_i` and `F_i` with any
  shift to the ladders of rungs labelled `1` with this shift, and diagrams to their foams: it has
  the values `HasFoamationValues`,
* commutes with the grading shifts,
* sends `E_i^(r) 1_λ` and `F_i^(r) 1_λ` with any shift to the ladder with one rung labelled `r` in
  the same direction with this shift, and the projection from the `r`-th power of `E_i` or `F_i` to
  the foam that joins the rungs,
* sends divided powers without such a ladder to zero.

The source's 2-functors on `U_Q(sl_m)` and these on its Karoubi envelope `U̇_Q(sl_m)` are the
same: every category of 1-morphisms of `Foam m` is idempotent complete, so a 2-functor extends
to the envelope, as the source does (p. 45) to reach the divided powers.

Convention: 1-morphisms go to the ladders up to isomorphism (p. 134), words by the coherent ones of `HasFoamationValues`. `front` numbers as p. 63, else from the back (Queffelec–Rose p. 29), dots to minus dots. On `U̇_Q` (p. 45); `x{t}` is its `x{-t}`, `W{t}` its `q^{-t}W`; bubbles `slBubble`; scalars p. 48. 

With nodes and uprights numbered from the front these are exactly the 2-functors isomorphic to the
foamation (`FoamCat.Sl2.isSkewHowe_iff_foamation`), and numbered from the back those isomorphic to
it after turning the numbering around (`FoamCat.Sl2.isSkewHowe_false_iff_foamation`).

See more: lqr-khovanov-homology-skew p.63
See more: lqr-khovanov-homology-skew p.134
See more: lqr-khovanov-homology-skew p.45
See more: lqr-khovanov-homology-skew p.65 -/
structure IsSkewHowe (front : Bool) (N : ℕ) (Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)) : Prop
    extends HasFoamationValues front N Φ where
  /-- The functors on 1-morphisms commute with the grading shifts. -/
  shift_comm : ∀ lam mu t, Nonempty (UdotSl.shift lam mu t ⋙ homImage Φ obj_eq lam mu ≅
    homImage Φ obj_eq lam mu ⋙ Foam.shift _ _ t)
  /-- The images of divided powers are the ladders with one rung. -/
  dividedPower : ∀ (e : ℤˣ) (i : Fin (m - 1)) (l : Rung m), l.step = (e, nodeFrom front i) →
    ∀ lam mu (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, l.label)] = mu) (t : ℤ),
      ∃ (ι : Φ.map (UdotSl.word (KacMoody.plainWord [(e, i, l.label)]) lam mu
              ((KacMoody.wordAct_plainWord _ _ lam).trans hw) (t + l.label * (1 - l.label) / 2)) ≅
            Foam.ladderSum _ _ (List.replicate l.label (.single l.step))
              (t + l.label * (1 - l.label) / 2))
          (κ : Φ.map ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower [(e, i, l.label)] lam mu hw))
            ≅ Foam.ladderSum _ _ [l] t),
        ι.inv ≫ Φ.map₂ (UdotSl.diagram 1 _ _) ≫ κ.hom =
          Foam.matrix (joinFoam (ofWeight N (weightFrom front lam)) l) _ _
  /-- Higher divided powers, which have no ladder, go to zero. -/
  dividedPower_zero : ∀ (e : ℤˣ) (i : Fin (m - 1)) (r : ℕ) lam mu hw, 3 ≤ r →
    IsZero (Φ.map (UdotSl.dividedPower [(e, i, r)] lam mu hw))

end FoamCat.Sl2
