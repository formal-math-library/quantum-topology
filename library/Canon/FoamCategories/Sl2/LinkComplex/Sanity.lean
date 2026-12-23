/-
Tests for the complexes of foams of ladders with crossings.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.FoamCategories.RickardComplex.Sanity
import Canon.FoamCategories.Sl2.CrossingComplex.Sanity
import Canon.Diagram.ReidemeisterEquivalence
import Canon.FoamCategories.Sl2.LinkHomology
import Canon.Khovanov.KhovanovHomology.Sanity
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.FurtherTheory.FoamCategories.SkewHoweComplexes
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedComplexes
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.CrossingInverses
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FactorComplexes
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.HopfValue
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.LadderDegrees
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.MoveUp
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.TurnShift
import Canon.Lemmas.FurtherTheory.Khovanov.CrossinglessDiagram
import Canon.Lemmas.FoamCategories.Sl2.CubeBracket
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Canon.Lemmas.FoamCategories.Sl2.WebNonzero
import Mathlib.Tactic

/-!
# Tests for complexes of ladders with crossings

* The foamation: the sum of the labels of a sequence and its weight lead back to it.  At parameter
  zero every other skew Howe 2-representation has the same functors, so it gives the factors of a
  composite the same complexes.
* Factors: a divided power is its ladder in degree `0`. On two uprights labelled `1` the crossings
  are the two-term complexes of the zip and of the unzip foam, whose differentials are not `0`. On
  other uprights either crossing is the rung that exchanges the labels, or the identity web if they
  are equal. Opposite crossings are inverse to each other.
* Rickard complexes: the terms of the complexes of `T_i` and of `T_i⁻¹` with the shifts `{s}` of the
  source.
* Composites: one factor is the complex of the factor, and a composite of two composites is the
  horizontal composite. A curl, the circle and the Hopf link have the values of the source.
* Oriented link diagrams: if the strands of every crossing run the same way, the complex is that of
  the composite, and any other crossing has the complex of the turned one. The complex does not
  depend on the composite that draws the diagram. Reidemeister moves multiply it by `q` to the
  change of the writhe. The foams from the identity web to it have Khovanov homology, and without
  crossings a basis of dotted cups. The empty link, the circle, the curls and both orientations of
  the Hopf link.
-/

namespace FoamCat.Sl2.LinkComplexSanity

open CategoryTheory Bicategory Limits PresentedBicategory FurtherTheory

noncomputable section

variable {m : ℕ} {ℓ ℓ' μ ν : Labels m}

/-! ### The foamation -/

/-- The sum of the labels `a_1, a_2, a_3, a_4 = 0, 1, 0, 2` and their differences `a_{i+1} - a_i`.
-/
theorem total_weight : total (![2, 0, 1, 0] : Labels 4) = 3 ∧
    weight (![2, 0, 1, 0] : Labels 4) = ![1, -1, 2] := by
  decide

/-- For the sum of the labels of `ℓ`, the foamation sends the weight of `ℓ` to `ℓ`. -/
theorem foamationZero_weight (ℓ : Labels m) :
    (foamationZero (total ℓ)).obj (UdotSl.obj m (weight ℓ)) = FoamZero.obj m (some ℓ) :=
  congrArg (FoamZero.obj m) (ofWeight_weight rfl)

section Independence

variable {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)} {lam mu : Fin (m - 1) → ℤ}
  {x y : Option (Labels m)}

/-- Any skew Howe 2-representation at parameter zero, on the 1-morphisms between two weights. -/
def atZero (hΦ : IsSkewHowe true N Φ) (hx : ofWeight N (lam ∘ Fin.rev) = x)
    (hy : ofWeight N (mu ∘ Fin.rev) = y) :
    (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ (FoamZero.obj m x ⟶ FoamZero.obj m y) :=
  homImage Φ hΦ.obj_eq lam mu ⋙ (Foam.toZero m).mapFunctor
    (Foam.obj m (ofWeight N (lam ∘ Fin.rev))) (Foam.obj m (ofWeight N (mu ∘ Fin.rev))) ⋙
      homCongr (congrArg (FoamZero.obj m) hx) (congrArg (FoamZero.obj m) hy)

/-- It has the functors of the foamation. -/
theorem imageZero_unique (hΦ : IsSkewHowe true N Φ) (hx : ofWeight N (lam ∘ Fin.rev) = x)
    (hy : ofWeight N (mu ∘ Fin.rev) = y) :
    Nonempty (imageZero N lam mu hx hy ≅ atZero hΦ hx hy) :=
  SkewHowe.nonempty_imageZero_iso hΦ hx hy

/-- It is additive. -/
theorem atZero_additive (hΦ : IsSkewHowe true N Φ) (hx : ofWeight N (lam ∘ Fin.rev) = x)
    (hy : ofWeight N (mu ∘ Fin.rev) = y) :
    (atZero hΦ hx hy).Additive := by
  obtain ⟨α⟩ := imageZero_unique hΦ hx hy
  have := imageZero_additive lam mu hx hy
  exact Functor.additive_of_iso α

/-- It gives a divided power its complex. -/
theorem rung_complex_unique (hΦ : IsSkewHowe true (total ℓ) Φ) (l : Rung m)
    (h : (Letter.rung l).act (some ℓ) = some ℓ')
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ'))] :
    Nonempty ((Letter.rung l).complex h ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      ((atZero hΦ (ofWeight_weight rfl) (Letter.ofWeight_weightAct (.rung l) rfl h)).obj
        (UdotSl.dividedPower [(l.step.1, l.step.node, l.label)] (weight ℓ) _ rfl))) := by
  obtain ⟨α⟩ := imageZero_unique hΦ (ofWeight_weight rfl)
    (Letter.ofWeight_weightAct (.rung l) rfl h)
  exact ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso (α.app _)⟩

/-- It gives a crossing its complex. -/
theorem crossing_complex_unique (hΦ : IsSkewHowe true (total ℓ) Φ) (a : Step m)
    (h : (Letter.crossing a).act (some ℓ) = some ℓ')
    (hx : ofWeight (total ℓ) (weight ℓ ∘ Fin.rev) = some ℓ)
    (hy : ofWeight (total ℓ) ((weight ℓ - slCoroot m a.node (weight ℓ) • slRoot m a.node) ∘
      Fin.rev) = some ℓ') :
    haveI := atZero_additive hΦ hx hy
    Nonempty ((Letter.crossing a).complex h ≅
      ((atZero hΦ hx hy).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rickardStep (a.1, a.node) (weight ℓ))) := by
  obtain ⟨α⟩ := imageZero_unique hΦ hx hy
  have := atZero_additive hΦ hx hy
  have := imageZero_additive _ _ hx hy
  rw [Letter.complex]
  exact ⟨(NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).app _⟩

end Independence

/-! ### Factors -/

/-- The ladder of a list of rungs as a complex in degree `p`, with the source's factor `q^(-t)`. -/
def ladderComplex (w : List (Rung m)) {x y : Option (Labels m)} (h : wordAct Rung.act w x = y)
    (t p : ℤ := 0) : CochainComplex (FoamZero.obj m x ⟶ FoamZero.obj m y) ℤ :=
  haveI : HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m y) :=
    hasZeroObject_of_hasFiniteBiproducts _
  (HomologicalComplex.single _ (ComplexShape.up ℤ) p).obj (FoamZero.web w t h)

/-- The complex of a divided power is its ladder in degree `0`. -/
theorem rung_complex (l : Rung m) (h : (Letter.rung l).act (some ℓ) = some ℓ') :
    Nonempty ((Letter.rung l).complex h ≅ ladderComplex [l] h) :=
  haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) :=
    hasZeroObject_of_hasFiniteBiproducts _
  SkewHowe.nonempty_rung_iso l h

/-- On two uprights labelled `1` the complexes of `T_i` and `T_i⁻¹` are those that the source draws,
of the zip and of the unzip foam. -/
theorem crossing_complex_one_one (a : Step m)
    (h : (Letter.crossing a).act (some ℓ) = some ℓ) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Nonempty ((Letter.crossing a).complex h ≅ crossingComplex a hl hr) :=
  nonempty_crossing_iso a h hl hr

/-- If a rung exchanges the two labels of a crossing, the crossing is this rung, whatever its sign:
the source's trivial braidings `Φ_2(F_i)`, `Φ_2(E_i)`, `Φ_2(F_i^(2))` and `Φ_2(E_i^(2))`. -/
theorem crossing_complex_rung (a : Step m)
    (h : (Letter.crossing a).act (some ℓ) = some ℓ') {l : Rung m} (hn : l.step.2 = a.2)
    (hl : (Letter.rung l).act (some ℓ) = some ℓ') :
    Nonempty ((Letter.crossing a).complex h ≅ (Letter.rung l).complex hl) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨e⟩ := SkewHowe.nonempty_crossing_iso_rung a h hn hl
  obtain ⟨f⟩ := SkewHowe.nonempty_rung_iso l hl
  exact ⟨e ≪≫ f.symm⟩

/-- A crossing of two uprights labelled `0`, or `2`, is the identity web, whatever its sign. -/
theorem crossing_complex_equal (a : Step m)
    (h : (Letter.crossing a).act (some ℓ) = some ℓ) (h1 : ℓ a.left ≠ 1) :
    Nonempty ((Letter.crossing a).complex h ≅ ladderComplex [] rfl) :=
  haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  SkewHowe.nonempty_crossing_iso_nil a h h1

/-- Isomorphic complexes have their differentials not `0` in the same degrees. -/
theorem d_ne_zero_of_iso {C : Type*} [Category C] [Preadditive C] {K L : CochainComplex C ℤ}
    (e : K ≅ L) {p q : ℤ} (hL : L.d p q ≠ 0) : K.d p q ≠ 0 := fun hK => by
  have he := e.hom.comm p q
  rw [hK, zero_comp] at he
  exact hL ((cancel_epi (e.hom.f p)).1 (he.trans comp_zero.symm))

/-- On `1, 1` the differentials of both crossings are not `0`, so their complexes are not the sums
of their terms. -/
theorem crossing_complex_d :
    ∃ h : ∀ e : ℤˣ, (Letter.crossing ((e, 0) : Step 2)).act (some ![1, 1]) = some ![1, 1],
      ((Letter.crossing ((1, 0) : Step 2)).complex (h 1)).d 0 1 ≠ 0 ∧
        ((Letter.crossing ((-1, 0) : Step 2)).complex (h (-1))).d (-1) 0 ≠ 0 := by
  have h : ∀ e : ℤˣ, (Letter.crossing ((e, 0) : Step 2)).act (some ![1, 1]) = some ![1, 1] := by
    decide
  obtain ⟨e⟩ := crossing_complex_one_one ((1, 0) : Step 2) (h 1) rfl rfl
  obtain ⟨f⟩ := crossing_complex_one_one ((-1, 0) : Step 2) (h (-1)) rfl rfl
  exact ⟨h, d_ne_zero_of_iso e (CrossingComplexSanity.d_pos_ne_zero rfl rfl),
    d_ne_zero_of_iso f (CrossingComplexSanity.d_neg_ne_zero rfl rfl)⟩

/-- Opposite crossings are inverse to each other up to homotopy, in either order and between all
labels: the differentials, the shifts and the sides of the two complexes fit. -/
theorem crossing_complex_inverse (a : Step m) (h : (Letter.crossing a).act (some ℓ) = some ℓ')
    (h' : (Letter.crossing a.reverse).act (some ℓ') = some ℓ) :
    Nonempty (HomotopyEquiv (hcompComplex
        ⟨(Letter.crossing a).complex h, Letter.complex_isBounded _ h⟩
        ⟨(Letter.crossing a.reverse).complex h', Letter.complex_isBounded _ h'⟩).1
      (identityComplex (FoamZero.obj m (some ℓ))).1) := by
  have hw : wordAct Letter.act [Letter.crossing a.reverse, .crossing a] (some ℓ) = some ℓ :=
    (congrArg (Letter.crossing a.reverse).act h).trans h'
  obtain ⟨c⟩ := SkewHowe.nonempty_wordComplex_append (v := [.crossing a]) h
    (w := [.crossing a.reverse]) h' hw
  obtain ⟨e⟩ := SkewHowe.nonempty_wordComplex_single (.crossing a) h
  obtain ⟨f⟩ := SkewHowe.nonempty_wordComplex_single (.crossing a.reverse) h'
  obtain ⟨g⟩ := SkewHowe.nonempty_wordComplex_inverse_step a hw
  exact ⟨((hcompComplexHomotopyEquiv (.ofIso e.symm) (.ofIso f.symm)).trans
    (.ofIso c.symm)).trans g⟩

/-! ### Rickard complexes -/

section Rickard

variable {i : Fin (m - 1)} {lam mu : Fin (m - 1) → ℤ}

/-- The source's shift `X{t}`, for which a dot is a morphism from `E_i` to `E_i{2}`. -/
abbrev braces (X : UdotSl.obj m lam ⟶ UdotSl.obj m mu) (t : ℤ) :
    UdotSl.obj m lam ⟶ UdotSl.obj m mu :=
  (UdotSl.shift lam mu (-t)).obj X

/-- Both orders of the two blocks with exponents `n + s` and `s` lead from `λ` to `s_i λ` for
`λ_i = n`, and with the opposite signs for `λ_i = -n`. -/
theorem block_weights (n s : ℕ) :
    (slCoroot m i lam = n →
      lam + QuantumGroup.Udot.wtDiv (slRoot m) [(-1, i, n + s), (1, i, s)] =
          lam - slCoroot m i lam • slRoot m i ∧
        lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, s), (-1, i, n + s)] =
          lam - slCoroot m i lam • slRoot m i) ∧
    (slCoroot m i lam = -n →
      lam + QuantumGroup.Udot.wtDiv (slRoot m) [(1, i, n + s), (-1, i, s)] =
          lam - slCoroot m i lam • slRoot m i ∧
        lam + QuantumGroup.Udot.wtDiv (slRoot m) [(-1, i, s), (1, i, n + s)] =
          lam - slCoroot m i lam • slRoot m i) := by
  constructor <;> intro hn <;> constructor <;>
    · simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hn, Units.val_neg, Units.val_one]
      push_cast
      module

/-- The terms of `T_i 1_λ`: `F_i^(n + s) E_i^(s) 1_λ{s}` for `λ_i = n ≥ 0` and
`E_i^(n + s) F_i^(s) 1_λ{s}` for `λ_i = -n < 0`. -/
theorem rickardStep_one_X (n s : ℕ) :
    (∀ hn : slCoroot m i lam = n, (rickardStep (1, i) lam).X s =
      braces (UdotSl.dividedPower [(-1, i, n + s), (1, i, s)] lam _
        ((block_weights n s).1 hn).1) s) ∧
    (∀ hn : slCoroot m i lam = -n, 0 < n → (rickardStep (1, i) lam).X s =
      braces (UdotSl.dividedPower [(1, i, n + s), (-1, i, s)] lam _
        ((block_weights n s).2 hn).1) s) := by
  have hd : ((QuantumGroup.glCartan m).d i : ℤ) * s = s := one_mul _
  rw [show rickardStep (1, i) lam = _ from if_pos rfl]
  refine ⟨fun hn => ?_, fun hn h0 => ?_⟩
  · have h := (RickardComplexSanity.rickardComplex_X_of_nonneg ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
      (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous i lam n s hn ((block_weights n s).1 hn).1 :)
    rw [hd] at h
    exact h
  · have h := (RickardComplexSanity.rickardComplex_X_of_neg ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
      (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous i lam n s hn h0 ((block_weights n s).2 hn).1 :)
    rw [hd] at h
    exact h

/-- The terms of `T_i⁻¹ 1_μ`, which are those of the adjoint of `T_i`: `E_i^(s) F_i^(n + s) 1_μ{-s}`
for `μ_i = n > 0` and `F_i^(s) E_i^(n + s) 1_μ{-s}` for `μ_i = -n ≤ 0`. -/
theorem rickardStep_neg_one_X (n s : ℕ) :
    (∀ hn : slCoroot m i mu = n, 0 < n → (rickardStep (-1, i) mu).X (-(s : ℤ)) =
      braces (UdotSl.dividedPower [(1, i, s), (-1, i, n + s)] mu _
        ((block_weights n s).1 hn).2) (-(s : ℤ))) ∧
    (∀ hn : slCoroot m i mu = -n, (rickardStep (-1, i) mu).X (-(s : ℤ)) =
      braces (UdotSl.dividedPower [(-1, i, s), (1, i, n + s)] mu _
        ((block_weights n s).2 hn).2) (-(s : ℤ))) := by
  have hd : ((QuantumGroup.glCartan m).d i : ℤ) * s = - -(s : ℤ) :=
    (one_mul _).trans (neg_neg _).symm
  rw [show rickardStep (-1, i) mu = _ from if_neg (by simp)]
  refine ⟨fun hn h0 => ?_, fun hn => ?_⟩
  · have h := (RickardComplexSanity.rickardComplexInv_X_of_pos ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
      (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous i mu n s hn h0 ((block_weights n s).1 hn).2 :)
    rw [hd] at h
    exact h
  · have h := (RickardComplexSanity.rickardComplexInv_X_of_nonpos ℤ (slRoot m) (slCoroot m)
      (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous i mu n s hn ((block_weights n s).2 hn).2 :)
    rw [hd] at h
    exact h

/-- The terms of the complex of the crossing `T_i` are the images of `F_i^(n + s) E_i^(s) 1_λ{s}`
for `λ_i = n ≥ 0` and of `E_i^(n + s) F_i^(s) 1_λ{s}` for `λ_i = -n < 0`, where `i` counts the node
from the other end. -/
theorem crossing_complex_X (h : (Letter.crossing ((1, i) : Step m)).act (some ℓ) = some ℓ')
    (hy : ofWeight (total ℓ) ((weight ℓ - slCoroot m i.rev (weight ℓ) • slRoot m i.rev) ∘ Fin.rev) =
      some ℓ') (n s : ℕ) :
    (∀ hn : slCoroot m i.rev (weight ℓ) = n, ((Letter.crossing ((1, i) : Step m)).complex h).X s =
      (imageZero (total ℓ) (weight ℓ) _ (ofWeight_weight rfl) hy).obj (braces
        (UdotSl.dividedPower [(-1, i.rev, n + s), (1, i.rev, s)] _ _
          ((block_weights n s).1 hn).1) s)) ∧
    (∀ hn : slCoroot m i.rev (weight ℓ) = -n, 0 < n →
      ((Letter.crossing ((1, i) : Step m)).complex h).X s =
        (imageZero (total ℓ) (weight ℓ) _ (ofWeight_weight rfl) hy).obj (braces
          (UdotSl.dividedPower [(1, i.rev, n + s), (-1, i.rev, s)] _ _
            ((block_weights n s).2 hn).1) s)) :=
  ⟨fun hn => congrArg (imageZero _ _ _ _ hy).obj ((rickardStep_one_X n s).1 hn),
    fun hn h0 => congrArg (imageZero _ _ _ _ hy).obj ((rickardStep_one_X n s).2 hn h0)⟩

/-- The terms of the complex of the crossing `T_i⁻¹` are the images of
`E_i^(s) F_i^(n + s) 1_λ{-s}` for `λ_i = n > 0` and of `F_i^(s) E_i^(n + s) 1_λ{-s}` for
`λ_i = -n ≤ 0`, where `i` counts the node from the other end. -/
theorem crossing_complex_neg_X (h : (Letter.crossing ((-1, i) : Step m)).act (some ℓ) = some ℓ')
    (hy : ofWeight (total ℓ) ((weight ℓ - slCoroot m i.rev (weight ℓ) • slRoot m i.rev) ∘ Fin.rev) =
      some ℓ') (n s : ℕ) :
    (∀ hn : slCoroot m i.rev (weight ℓ) = n, 0 < n →
      ((Letter.crossing ((-1, i) : Step m)).complex h).X (-(s : ℤ)) =
        (imageZero (total ℓ) (weight ℓ) _ (ofWeight_weight rfl) hy).obj (braces
          (UdotSl.dividedPower [(1, i.rev, s), (-1, i.rev, n + s)] _ _ ((block_weights n s).1 hn).2)
          (-(s : ℤ)))) ∧
    (∀ hn : slCoroot m i.rev (weight ℓ) = -n,
      ((Letter.crossing ((-1, i) : Step m)).complex h).X (-(s : ℤ)) =
        (imageZero (total ℓ) (weight ℓ) _ (ofWeight_weight rfl) hy).obj (braces
          (UdotSl.dividedPower [(-1, i.rev, s), (1, i.rev, n + s)] _ _ ((block_weights n s).2 hn).2)
          (-(s : ℤ)))) :=
  ⟨fun hn h0 => congrArg (imageZero _ _ _ _ hy).obj ((rickardStep_neg_one_X n s).1 hn h0),
    fun hn => congrArg (imageZero _ _ _ _ hy).obj ((rickardStep_neg_one_X n s).2 hn)⟩

end Rickard

/-! ### Composites -/

/-- The composite of one factor has the complex of the factor, and a composite `w v` of two
composites has the horizontal composite of theirs. -/
theorem wordComplex_factors :
    (∀ (L : Letter m) {ℓ ℓ' : Labels m} (h : L.act (some ℓ) = some ℓ'),
      Nonempty ((wordComplex [L] h).1 ≅ L.complex h)) ∧
    ∀ {v w : List (Letter m)} {ℓ μ ν : Labels m} (hv : wordAct Letter.act v (some ℓ) = some μ)
      (hw : wordAct Letter.act w (some μ) = some ν)
      (hwv : wordAct Letter.act (w ++ v) (some ℓ) = some ν),
      Nonempty ((wordComplex (w ++ v) hwv).1 ≅
        (hcompComplex (wordComplex v hv) (wordComplex w hw)).1) :=
  ⟨fun L _ _ h => SkewHowe.nonempty_wordComplex_single L h,
    fun hv _ hwv => SkewHowe.nonempty_wordComplex_append hv _ hwv⟩

/-- The composites of one crossing of `1, 1` have the complex of the crossing, with its
differential: horizontal composites are not the sums of their terms, and keep the sign of the
crossing. -/
theorem wordComplex_crossing :
    ∃ h : ∀ e : ℤˣ, (Letter.crossing ((e, 0) : Step 2)).act (some ![1, 1]) = some ![1, 1],
      (∀ e, Nonempty ((wordComplex [.crossing ((e, 0) : Step 2)] (h e)).1 ≅
        (Letter.crossing ((e, 0) : Step 2)).complex (h e))) ∧
      (wordComplex [.crossing ((1, 0) : Step 2)] (h 1)).1.d 0 1 ≠ 0 ∧
      (wordComplex [.crossing ((-1, 0) : Step 2)] (h (-1))).1.d (-1) 0 ≠ 0 := by
  obtain ⟨h, h₁, h₂⟩ := crossing_complex_d
  have key := fun e => SkewHowe.nonempty_wordComplex_single (.crossing ((e, 0) : Step 2)) (h e)
  obtain ⟨e⟩ := key 1
  obtain ⟨f⟩ := key (-1)
  exact ⟨h, key, d_ne_zero_of_iso e h₁, d_ne_zero_of_iso f h₂⟩

/-- A crossing of a strand labelled `1` with one side of a circle, which gives a curl, is the strand
multiplied by `q⁻¹` for `T_i` and by `q` for `T_i⁻¹`, up to homotopy. -/
theorem wordComplex_curl {a c : Step m} (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1))
    (hw : wordAct Letter.act [.rung (.single c), .crossing a, .rung (.single c.reverse)] (some ℓ) =
      some ℓ) :
    Nonempty (HomotopyEquiv (wordComplex _ hw).1 (ladderComplex [] rfl a.1)) :=
  haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  LinkValues.nonempty_curl hs ht hac hw

/-- The circle: a cup and a cap. -/
def circle : List (Letter 2) := [.rung (.single (1, 0)), .rung (.single (-1, 0))]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The circle is `q + q⁻¹` times the identity web, in degree `0`. -/
theorem wordComplex_circle (hw : wordAct Letter.act circle (some ![2, 0]) = some ![2, 0]) :
    Nonempty (HomotopyEquiv (wordComplex circle hw).1
      (ladderComplex [] rfl (-1) ⊞ ladderComplex [] rfl 1)) := by
  let x : FoamZero 2 := FoamZero.obj 2 (some ![2, 0])
  let y : FoamZero 2 := FoamZero.obj 2 (some ![1, 1])
  have : HasZeroObject (x ⟶ x) := hasZeroObject_of_hasFiniteBiproducts _
  have : HasZeroObject (y ⟶ y) := hasZeroObject_of_hasFiniteBiproducts _
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (HomologicalComplex.single (x ⟶ x) (ComplexShape.up ℤ) 0)
  have hμ : wordAct Rung.act [.single (-1, 0)] (some ![2, 0]) = some ![1, 1] := by decide
  have hμ' : wordAct Rung.act [.single (1, 0)] (some ![1, 1]) = some ![2, 0] := by decide
  obtain ⟨e⟩ := LinkValues.nonempty_between (l := .single (1, 0)) (l' := .single (-1, 0)) hμ
    (w := []) rfl hμ' hw
  obtain ⟨f⟩ := LinkValues.nonempty_circle (d := ((1, 0) : Step 2)) (ℓ := ![2, 0]) rfl rfl (t := 0)
    (t₁ := -1) (t₂ := 1) rfl rfl hμ hμ'
  exact ⟨e.trans (.ofIso ((HomologicalComplex.singleMapHomologicalComplex _ _ 0).app _ ≪≫
    (HomologicalComplex.single (x ⟶ x) (ComplexShape.up ℤ) 0).mapIso f ≪≫ Functor.mapBiprod _ _ _))⟩

/-- The labels below and above the Hopf link. -/
def hopfEnds : Labels 4 := ![2, 0, 2, 0]

/-- They are those of a link. -/
theorem isClosedLabels_hopfEnds : IsClosedLabels hopfEnds := by
  unfold IsClosedLabels
  decide

/-- The Hopf link: two cups, two crossings `T_2` and two caps. -/
def hopfWord : List (Letter 4) :=
  [.rung (.single (1, 0)), .rung (.single (1, 2)), .crossing (1, 1), .crossing (1, 1),
    .rung (.single (-1, 2)), .rung (.single (-1, 0))]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The Hopf link is `1 + q⁻²` times the identity web in degree `0` and `q⁴ + q²` times it in degree
`2`, up to homotopy. -/
theorem wordComplex_hopf (hw : wordAct Letter.act hopfWord (some hopfEnds) = some hopfEnds) :
    Nonempty (HomotopyEquiv (wordComplex hopfWord hw).1
      ((ladderComplex [] rfl ⊞ ladderComplex [] rfl 2) ⊞
        (ladderComplex [] rfl (-4) 2 ⊞ ladderComplex [] rfl (-2) 2))) := by
  let x : FoamZero 4 := FoamZero.obj 4 (some hopfEnds)
  have : HasZeroObject (x ⟶ x) := hasZeroObject_of_hasFiniteBiproducts _
  have hP := fun p => preservesBinaryBiproducts_of_preservesBiproducts
    (HomologicalComplex.single (x ⟶ x) (ComplexShape.up ℤ) p)
  have hμ : wordAct Rung.act [.single (-1, 0)] (some hopfEnds) = some ![1, 1, 2, 0] := by decide
  obtain ⟨e⟩ := LinkValues.nonempty_hopf (m := 4) (1 : Fin 3) (c := (1, 2)) (d := (1, 0)) rfl rfl hμ
    rfl rfl (by decide) hw
  exact ⟨e.trans (.ofIso (biprod.mapIso (Functor.mapBiprod _ _ _) (Functor.mapBiprod _ _ _)))⟩

/-! ### Link diagrams -/

/-- Each crossing of two strands that run the same way adds `0` to the turning shift, and each other
crossing adds its sign. So if the strands of every crossing run the same way, the complex of the
diagram is the composite of the complexes of its letters. -/
theorem link_parallel (hℓ : IsClosedLabels ℓ)
    (w : List (Letter m)) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (o : (linkDiagram ℓ w).Orientation) :
    turnShift ℓ w o = (∑ c : (linkDiagram ℓ w).Crossing,
        if o.out (c, 0) = o.out (c, 1) then 0 else (linkDiagram ℓ w).sign o c) ∧
      ((∀ c, o.out (c, 0) = o.out (c, 1)) →
        Nonempty ((linkComplex hℓ w hw o).1 ≅ (wordComplex w hw).1)) :=
  ⟨Sl2Homology.turnShift_eq_sum hℓ hw o,
    Sl2Homology.nonempty_linkComplex_of_parallel hℓ w hw o⟩

/-- Property. Two composites that draw one oriented diagram have homotopy equivalent complexes. So a
crossing may be turned by cups and caps, which changes the letter that draws it. -/
theorem link_of_isoCarrying (hℓ : IsClosedLabels ℓ)
    {w w' : List (Letter m)} (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (hw' : wordAct Letter.act w' (some ℓ) = some ℓ) {o : (linkDiagram ℓ w).Orientation}
    {o' : (linkDiagram ℓ w').Orientation}
    (hD : (linkDiagram ℓ w').IsoCarrying (linkDiagram ℓ w) o'.out o.out) :
    Nonempty (HomotopyEquiv (linkComplex hℓ w hw o).1 (linkComplex hℓ w' hw' o').1) :=
  Sl2Homology.nonempty_linkComplex_homotopyEquiv hℓ hw hw' hD.writhe_eq fun h k => by
    obtain ⟨e⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_of_isoCarrying _ _ o' o hD
      (linkDiagram ℓ w').isPlanar h k
    exact ⟨e.toAddEquiv⟩

/-- A circle with a crossing of its two sides, which run opposite ways. -/
def crossedCircle (e : ℤˣ) : List (Letter 4) :=
  [.rung (.single (1, 0)), .crossing (e, 0), .rung (.single (-1, 0))]

/-- The same diagram with the crossing turned by a cup and a cap, and drawn by the other letter. -/
def turnedCircle (e : ℤˣ) : List (Letter 4) :=
  [.rung (.single (1, 0)), .rung (.single (1, 2)), .crossing (-e, 1), .rung (.single (-1, 2)),
    .rung (.single (-1, 0))]

/-- A direction of the circle. -/
def crossedOut (e : ℤˣ) : (linkDiagram hopfEnds (crossedCircle e)).Orientation where
  out d := d.2 == 1 || d.2 == 2
  out_edge := by revert e; decide +kernel
  out_opp := by revert e; decide +kernel
  loopDir _ := true

/-- The same direction of the circle. -/
def turnedOut (e : ℤˣ) : (linkDiagram hopfEnds (turnedCircle e)).Orientation where
  out d := d.2 == 0 || d.2 == 1
  out_edge := by revert e; decide +kernel
  out_opp := by revert e; decide +kernel
  loopDir _ := true

/-- A crossing of two strands that run opposite ways has the complex of the turned crossing, in
which they run the same way. -/
theorem link_turned (e : ℤˣ) :
    ∃ (hℓ : IsClosedLabels hopfEnds)
      (hw : wordAct Letter.act (crossedCircle e) (some hopfEnds) = some hopfEnds)
      (hw' : wordAct Letter.act (turnedCircle e) (some hopfEnds) = some hopfEnds),
      Nonempty (HomotopyEquiv (linkComplex hℓ (crossedCircle e) hw (crossedOut e)).1
        (wordComplex (turnedCircle e) hw').1) := by
  have hℓ := isClosedLabels_hopfEnds
  have hw : wordAct Letter.act (crossedCircle e) (some hopfEnds) = some hopfEnds := by
    revert e
    decide
  have hw' : wordAct Letter.act (turnedCircle e) (some hopfEnds) = some hopfEnds := by
    revert e
    decide
  obtain ⟨f⟩ := link_of_isoCarrying hℓ hw hw' (o := crossedOut e) (o' := turnedOut e)
    (by revert e; decide +kernel)
  obtain ⟨g⟩ := (link_parallel hℓ _ hw' (turnedOut e)).2 fun _ => rfl
  exact ⟨hℓ, hw, hw', ⟨f.trans (.ofIso g)⟩⟩

/-- Property. The foams from the identity web to the complex of an oriented link diagram have the
Khovanov homology of the diagram as their homology, with the degree moved by the writhe. The order
of the labels `0` and `2` below the diagram does not matter. -/
theorem link_khovanov (hℓ : IsClosedLabels ℓ)
    (w : List (Letter m)) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (o : (linkDiagram ℓ w).Orientation) (h k : ℤ) :
    Nonempty ((((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (linkComplex hℓ w hw o).1).homology h ≃+
        KhovanovB.khovanovHomology (linkDiagram ℓ w) o h (k + (linkDiagram ℓ w).writhe o)) :=
  Sl2Homology.nonempty_homology_linkComplex hℓ w hw o rfl

/-- Property. A diagram without crossings contributes `2` to the number of its circles: the foams
from the identity web to its complex have a basis of cups on the circles, each without a dot, of
degree `1`, or with one dot, of degree `-1`. -/
theorem link_web (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (hc : (linkDiagram ℓ w).numCrossings = 0)
    (o : (linkDiagram ℓ w).Orientation) (k : ℤ) :
    Nonempty ((((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (linkComplex hℓ w hw o).1).homology 0 ≃+
        ({c : Fin (linkDiagram ℓ w).loops → Bool // ∑ i, (if c i then (-1 : ℤ) else 1) = k} →
          ℤ)) := by
  have : IsEmpty (linkDiagram ℓ w).Crossing := ⟨fun c => absurd c.isLt (by omega)⟩
  obtain ⟨e⟩ := link_khovanov hℓ w hw o 0 k
  obtain ⟨f⟩ := (Crossingless.khovanovHomology_linearEquiv hc o 0
    (k + (linkDiagram ℓ w).writhe o)).2
  have h0 : (linkDiagram ℓ w).writhe o = 0 := Finset.sum_of_isEmpty _
  rw [h0, add_zero] at e f
  exact ⟨e.trans f.toAddEquiv⟩

/-- The Khovanov homology of diagrams that differ by a Reidemeister move. -/
theorem khovanov_move {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {τ}
    (hτ : Diagram.PD.IsOrientedReidemeisterMove τ ⟨D, o⟩ ⟨D', o'⟩) (h k : ℤ) :
    Nonempty (KhovanovB.khovanovHomology D o h k ≃+ KhovanovB.khovanovHomology D' o' h k) := by
  rcases hτ with ⟨hm, -⟩ | ⟨hm, -⟩
  · exact (KhovanovB.KhovanovHomologySanity.khovanovHomology_of_isOrientedMove τ _ _ hm
      D.isPlanar D'.isPlanar h k).map (·.toAddEquiv)
  · exact (KhovanovB.KhovanovHomologySanity.khovanovHomology_of_isOrientedMove τ _ _ hm
      D'.isPlanar D.isPlanar h k).map (·.symm.toAddEquiv)

/-- The Khovanov homology of diagrams that are related by Reidemeister moves. -/
theorem khovanov_equivalent {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
    (hR : Diagram.PD.OrientedReidemeisterEquivalent Set.univ ⟨D, o⟩ ⟨D', o'⟩) (h k : ℤ) :
    Nonempty (KhovanovB.khovanovHomology D o h k ≃+ KhovanovB.khovanovHomology D' o' h k) := by
  have key : ∀ Y : Σ D : Diagram.PD, D.Orientation,
      Diagram.PD.OrientedReidemeisterEquivalent Set.univ ⟨D, o⟩ Y →
        Nonempty (KhovanovB.khovanovHomology D o h k ≃+ KhovanovB.khovanovHomology Y.1 Y.2 h k) :=
      fun Y hY => by
    induction hY with
    | refl => exact ⟨.refl _⟩
    | @tail Y Z _ hs ih =>
      obtain ⟨e⟩ := ih
      rcases hs with hs | ⟨τ, -, hs⟩
      · obtain ⟨f⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_of_isoCarrying _ _ Y.2 Z.2
          hs Y.1.isPlanar h k
        exact ⟨e.trans f.symm.toAddEquiv⟩
      · exact (khovanov_move hs h k).map e.trans
  exact key _ hR

section Moves

variable (hℓ : IsClosedLabels ℓ) {w w' : List (Letter m)}
  (hw : wordAct Letter.act w (some ℓ) = some ℓ) (hw' : wordAct Letter.act w' (some ℓ) = some ℓ)
  {o : (linkDiagram ℓ w).Orientation} {o' : (linkDiagram ℓ w').Orientation}
  (hR : Diagram.PD.OrientedReidemeisterEquivalent Set.univ ⟨linkDiagram ℓ w, o⟩
    ⟨linkDiagram ℓ w', o'⟩)

include hR

/-- Property. Diagrams of one link with the same writhe, so also diagrams of one framed link, have
homotopy equivalent complexes. -/
theorem link_framed (ht : (linkDiagram ℓ w).writhe o = (linkDiagram ℓ w').writhe o') :
    Nonempty (HomotopyEquiv (linkComplex hℓ w hw o).1 (linkComplex hℓ w' hw' o').1) :=
  Sl2Homology.nonempty_linkComplex_homotopyEquiv hℓ hw hw' ht (khovanov_equivalent hR)

/-- Property. Multiplied by `q` to the writhe, the complex does not depend on the framing: all
diagrams of one link have the same, up to homotopy. -/
theorem link_reidemeister : Nonempty (HomotopyEquiv
    (((FoamZero.shift _ _ (-(linkDiagram ℓ w).writhe o)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (linkComplex hℓ w hw o).1)
    (((FoamZero.shift _ _ (-(linkDiagram ℓ w').writhe o')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (linkComplex hℓ w' hw' o').1)) :=
  Sl2Homology.nonempty_linkComplex_shift hℓ hw hw' (khovanov_equivalent hR) (by ring)

end Moves

/-- The empty link has the identity web in degree `0`. -/
theorem link_nil (hℓ : IsClosedLabels ℓ) (o : (linkDiagram ℓ []).Orientation) :
    Nonempty ((linkComplex hℓ [] rfl o).1 ≅ ladderComplex [] (rfl : _ = some ℓ)) :=
  have hc : (linkDiagram ℓ []).numCrossings = 0 :=
    (by decide +kernel : (Diagram.Sliced.toPD []).numCrossings = 0)
  (link_parallel hℓ [] rfl o).2 fun c => absurd c.isLt (by omega)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The circle is `q + q⁻¹` times the identity web, in degree `0`. -/
theorem link_circle :
    ∃ (hℓ : IsClosedLabels (![2, 0] : Labels 2))
      (hw : wordAct Letter.act circle (some ![2, 0]) = some ![2, 0]),
      ∀ o : (linkDiagram ![2, 0] circle).Orientation,
        Nonempty (HomotopyEquiv (linkComplex hℓ circle hw o).1
          (ladderComplex [] rfl (-1) ⊞ ladderComplex [] rfl 1)) := by
  have hℓ : IsClosedLabels (![2, 0] : Labels 2) := by
    unfold IsClosedLabels
    decide
  have hw : wordAct Letter.act circle (some ![2, 0]) = some ![2, 0] := by decide
  have hc : (linkDiagram ![2, 0] circle).numCrossings = 0 := by decide +kernel
  refine ⟨hℓ, hw, fun o => ?_⟩
  obtain ⟨e⟩ := (link_parallel hℓ circle hw o).2 fun c => absurd c.isLt (by omega)
  obtain ⟨f⟩ := wordComplex_circle hw
  exact ⟨(HomotopyEquiv.ofIso e).trans f⟩

/-- A curl: the circle with a crossing between its two halves. -/
def curl (e : ℤˣ) : List (Letter 2) :=
  [.rung (.single (1, 0)), .crossing (e, 0), .rung (.single (-1, 0))]

/-- A direction of the curl with a positive crossing. -/
def curlPos : (linkDiagram ![2, 0] (curl (-1))).Orientation where
  out d := d.2 == 1 || d.2 == 2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- A direction of the curl with a negative crossing. -/
def curlNeg : (linkDiagram ![2, 0] (curl 1)).Orientation where
  out d := d.2 == 1 || d.2 == 2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- A direction of the circle. -/
def circleUp : (linkDiagram ![2, 0] circle).Orientation :=
  ⟨fun _ => true, by decide +kernel, by decide +kernel, fun _ => true⟩

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- A positive curl multiplies the circle by `q⁻¹` and a negative one by `q`. -/
theorem link_curl :
    ∃ (hℓ : IsClosedLabels (![2, 0] : Labels 2))
      (hw : ∀ e, wordAct Letter.act (curl e) (some ![2, 0]) = some ![2, 0]),
      Nonempty (HomotopyEquiv (linkComplex hℓ (curl (-1)) (hw _) curlPos).1
        (ladderComplex [] rfl 0 ⊞ ladderComplex [] rfl 2)) ∧
      Nonempty (HomotopyEquiv (linkComplex hℓ (curl 1) (hw _) curlNeg).1
        (ladderComplex [] rfl (-2) ⊞ ladderComplex [] rfl 0)) := by
  let x : FoamZero 2 := FoamZero.obj 2 (some ![2, 0])
  have : HasZeroObject (x ⟶ x) := hasZeroObject_of_hasFiniteBiproducts _
  have hw : ∀ e, wordAct Letter.act (curl e) (some ![2, 0]) = some ![2, 0] := by decide
  obtain ⟨hℓ, hc, he⟩ := link_circle
  obtain ⟨e⟩ := he circleUp
  have key : ∀ t, Nonempty (HomotopyEquiv (((FoamZero.shift x x t).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (linkComplex hℓ circle hc circleUp).1)
        (ladderComplex [] rfl (-1 + t) ⊞ ladderComplex [] rfl (1 + t))) := fun t => by
    have := preservesBinaryBiproducts_of_preservesBiproducts
      ((FoamZero.shift x x t).mapHomologicalComplex (ComplexShape.up ℤ))
    exact ⟨((FoamZero.shift x x t).mapHomotopyEquiv e).trans (.ofIso (Functor.mapBiprod _ _ _ ≪≫
      biprod.mapIso ((HomologicalComplex.singleMapHomologicalComplex _ _ 0).app _)
        ((HomologicalComplex.singleMapHomologicalComplex _ _ 0).app _)))⟩
  have move : ∀ (e : ℤˣ) (o : (linkDiagram ![2, 0] (curl e)).Orientation) τ (t : ℤ),
      Diagram.PD.IsOrientedReidemeisterMove τ ⟨linkDiagram ![2, 0] (curl e), o⟩
        ⟨linkDiagram ![2, 0] circle, circleUp⟩ →
      (linkDiagram ![2, 0] (curl e)).writhe o = (linkDiagram ![2, 0] circle).writhe circleUp + t →
      Nonempty (HomotopyEquiv (linkComplex hℓ (curl e) (hw e) o).1
        (((FoamZero.shift x x t).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (linkComplex hℓ circle hc circleUp).1)) := fun e o τ t hτ ht => by
    obtain ⟨f⟩ := Sl2Homology.nonempty_linkComplex_shift hℓ (hw e) hc (khovanov_move hτ)
      (t := 0) ((add_zero _).trans ht)
    exact ⟨(HomotopyEquiv.ofIso ((NatIso.mapHomologicalComplex (Sl2Homology.shiftZeroIso x x)
      (ComplexShape.up ℤ)).app _).symm).trans f⟩
  obtain ⟨f⟩ := move (-1) curlPos (.inl (true, false)) 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨g⟩ := move 1 curlNeg (.inl (true, true)) (-1) (by decide +kernel) (by decide +kernel)
  exact ⟨hℓ, hw, (key 1).map f.trans, (key (-1)).map g.trans⟩

/-- A ladder moved in both gradings. -/
def movedLadderIso (w : List (Rung m)) {x y : Option (Labels m)} (h : wordAct Rung.act w x = y)
    {t p n t' p' : ℤ} (ht : t - n = t') (hp : p + n = p') :
    (Sl2Homology.moved n).obj (ladderComplex w h t p) ≅ ladderComplex w h t' p' :=
  haveI : HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m y) :=
    hasZeroObject_of_hasFiniteBiproducts _
  Sl2Homology.movedSingleIso n (FoamZero.web w t h) hp ≪≫ eqToIso (by rw [← ht]; rfl)

/-- The Hopf link with the middle strands running the same way. -/
def hopfSame : (linkDiagram hopfEnds hopfWord).Orientation where
  out d := d.2 == 0 || d.2 == 1
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The Hopf link with the middle strands running opposite ways. -/
def hopfOpposite : (linkDiagram hopfEnds hopfWord).Orientation where
  out d := if d.1.val = 0 then d.2 == 0 || d.2 == 3 else d.2 == 1 || d.2 == 2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The Hopf link with two positive crossings is `1 + q⁻²` times the identity web in degree `0` and
`q⁴ + q²` times it in degree `2`, up to homotopy. With one component reversed both crossings are
turned and negative, and both gradings are two lower. -/
theorem link_hopf :
    ∃ (hℓ : IsClosedLabels hopfEnds)
      (hw : wordAct Letter.act hopfWord (some hopfEnds) = some hopfEnds),
      Nonempty (HomotopyEquiv (linkComplex hℓ hopfWord hw hopfSame).1
        ((ladderComplex [] rfl ⊞ ladderComplex [] rfl 2) ⊞
          (ladderComplex [] rfl (-4) 2 ⊞ ladderComplex [] rfl (-2) 2))) ∧
      Nonempty (HomotopyEquiv (linkComplex hℓ hopfWord hw hopfOpposite).1
        ((ladderComplex [] rfl 2 (-2) ⊞ ladderComplex [] rfl 4 (-2)) ⊞
          (ladderComplex [] rfl (-2) ⊞ ladderComplex [] rfl))) := by
  have hw : wordAct Letter.act hopfWord (some hopfEnds) = some hopfEnds := by decide
  obtain ⟨e⟩ := wordComplex_hopf hw
  have key : ∀ (n : ℤ), Nonempty (HomotopyEquiv (moveUp (wordComplex hopfWord hw) n).1
      ((ladderComplex [] rfl (0 - n) (0 + n) ⊞ ladderComplex [] rfl (2 - n) (0 + n)) ⊞
        (ladderComplex [] rfl (-4 - n) (2 + n) ⊞ ladderComplex [] rfl (-2 - n) (2 + n)))) :=
      fun n => by
    have := preservesBinaryBiproducts_of_preservesBiproducts (Sl2Homology.moved (m := 4)
      (a := FoamZero.obj 4 (some hopfEnds)) (b := FoamZero.obj 4 (some hopfEnds)) n)
    obtain ⟨f⟩ := Sl2Homology.nonempty_moved n e
    exact ⟨f.trans (.ofIso (Functor.mapBiprod _ _ _ ≪≫ biprod.mapIso
      (Functor.mapBiprod _ _ _ ≪≫ biprod.mapIso (movedLadderIso _ _ rfl rfl)
        (movedLadderIso _ _ rfl rfl))
      (Functor.mapBiprod _ _ _ ≪≫ biprod.mapIso (movedLadderIso _ _ rfl rfl)
        (movedLadderIso _ _ rfl rfl))))⟩
  have h₁ : turnShift hopfEnds hopfWord hopfSame = 0 := by decide +kernel
  have h₂ : turnShift hopfEnds hopfWord hopfOpposite = -2 := by decide +kernel
  refine ⟨isClosedLabels_hopfEnds, hw, ?_, ?_⟩
  exacts [h₁ ▸ key _, h₂ ▸ key _]

/-- The complexes of the two Hopf links are not homotopy equivalent. -/
theorem link_hopf_ne :
    ∃ (hℓ : IsClosedLabels hopfEnds)
      (hw : wordAct Letter.act hopfWord (some hopfEnds) = some hopfEnds),
      IsEmpty (HomotopyEquiv (linkComplex hℓ hopfWord hw hopfSame).1
        (linkComplex hℓ hopfWord hw hopfOpposite).1) := by
  have : HasZeroObject (FoamZero.obj 4 (some hopfEnds) ⟶ FoamZero.obj 4 (some hopfEnds)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  have h02 : ∀ j, hopfEnds j = 0 ∨ hopfEnds j = 2 := by decide
  obtain ⟨hℓ, hw, ⟨e⟩, ⟨f⟩⟩ := link_hopf
  refine ⟨hℓ, hw, ⟨fun g => ?_⟩⟩
  have h := (ShiftedHoms.hasHoms_four (h := 2) (k := 2) h02).symm.trans
    ((ShiftedHoms.hasHoms_congr ((e.symm.trans g).trans f)).trans (ShiftedHoms.hasHoms_four h02))
  norm_num at h

end

end FoamCat.Sl2.LinkComplexSanity
