import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.BraidRep.Scalar
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.DefectTQFT.GModular.Anomaly
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.DefectTQFT.HQFT.NeutralRank
import Canon.Lemmas.DefectTQFT.HQFT.RowLoop
import Canon.Lemmas.DefectTQFT.HQFT.UnknotMeridian
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Modular
import Canon.Lemmas.FurtherTheory.GraphHQFT.CanonicalRank
import Canon.Lemmas.FurtherTheory.GraphHQFT.ClosedBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Eval
import Canon.Lemmas.FurtherTheory.SurgeryInvariant.Semion
import Canon.Lemmas.FurtherTheory.SurgeryInvariant.SimplyConnected
import Canon.Lemmas.Supplements.SurgeryInvariant.FramedMarkov
import Canon.Lemmas.Supplements.SurgeryInvariant.Isotopy
import Canon.Lemmas.Kirby.SurgeryUnique
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.KeyChainLinking
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernarySphere
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedTwist
import Canon.Lemmas.TensorCat.GCrossed.SelfGraded
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.TensorCat.GRibbon.Sanity

/-!
# Tests for the surgery invariant with colours in a crossed category

* The rows of a labelled braid: the product of the degrees along a row is preserved, a letter and
  its inverse cancel, the braid relation holds, the strand that passes over keeps its colour.
* The invariant of a coloured closed braid is the value of the functor of coloured `G`-graphs, so it
  is invariant under isotopy.  Two words of one braid have the same invariant, and so have `u v` and
  `v u`; a curl multiplies it by a twist, and two opposite curls do not change it.  In a `G`-modular
  category it is the scalar of an endomorphism of the unit object.
* Its values in every crossed category: the Hopf link gives the S-matrix, which is symmetric, and
  the unknots with framing `1` and `-1` give the Gauss sums.
* The invariant of a coloured closed braid: `1` on the empty link; for a braided category with
  trivial action and one colour, the trace of the braid in its representation on the tensor
  power; on the lines of a crossed module, the values of the unknots of framing `0`, `1` and `-1`
  and of the Hopf link, with a non-trivial action.
* The rank and the Gauss sums of the neutral component: the left and the right dimension enter the
  rank once each; with infinitely many simple objects every scalar is a rank.
* The loops around the slots, of linking number `+1` with their strands; the loop around all slots,
  whose class is the product of the degrees from left to right.
* The presentations: of the 3-sphere by the empty braid, by the unknot without crossings of a
  manifold homeomorphic to `S¹ × S²` with a map of any degree on the meridian, which is `1` for a
  constant map; a presentation is one of the manifold by surgery on the framed closure of the braid.
* The surgery invariant: for the canonical rank of an anomaly free category the formula has no
  signature; the lines of order three have an anomaly.  Its values on the 3-sphere in a modular
  category, with examples, and on `S¹ × S²`, which is `1`; in the semion category graded by its
  labels, where it depends on the map.
-/

namespace DefectTQFT.SurgeryInvariantSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB
open ReshetikhinTuraev (Component)
open Supplements (crossRow_not length_crossRow comp_heq whiskerLeft_heq)

universe w w' v' v u

section Rows

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G)

/-- The product of the degrees along a row. -/
def rowDegree (r : List (G × ι)) : G :=
  (r.map (strandDegree d)).prod

/-- A crossing keeps the product of the degrees along a row, read from left to right. -/
theorem rowDegree_crossRow : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    rowDegree d (crossRow d i e r) = rowDegree d r
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, a :: b :: r => by
    simp [rowDegree, crossRow, strandDegree, mul_assoc]
  | 0, false, a :: b :: r => by
    simp [rowDegree, crossRow, strandDegree, mul_assoc]
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => by
    simp only [rowDegree, crossRow, List.map_cons, List.prod_cons]
    exact congrArg (strandDegree d a * ·) (rowDegree_crossRow i e r)

/-- A letter and its inverse cancel. -/
theorem crossRow_cancel (i : ℕ) (e : Bool) (r : List (G × ι)) :
    crossRow d i (!e) (crossRow d i e r) = r :=
  crossRow_not d i e r

/-- A braid word keeps the number of strands. -/
theorem length_wordRow {n : ℕ} (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)) :
    (wordRow d w r).length = r.length :=
  Supplements.length_wordRow d w r

/-- The braid relation on three strands. -/
theorem crossRow_braid (a b c : G × ι) (r : List (G × ι)) :
    crossRow d 0 true (crossRow d 1 true (crossRow d 0 true (a :: b :: c :: r))) =
      crossRow d 1 true (crossRow d 0 true (crossRow d 1 true (a :: b :: c :: r))) := by
  simp [crossRow, strandDegree, mul_assoc]

/-- At a crossing of two strands of degrees the transpositions `(0 1)` and `(1 2)` the strand
passing over keeps its colour; the other is moved by `(0 1)`, to the degree `(0 2)`. -/
theorem crossRow_swap :
    let d : Bool → Equiv.Perm (Fin 3) := fun i => bif i then Equiv.swap 0 1 else Equiv.swap 1 2
    crossRow d 0 true [(1, true), (1, false)] = [(Equiv.swap 0 1, false), (1, true)] ∧
      strandDegree d (Equiv.swap 0 1, false) = Equiv.swap 0 2 ∧
      crossRow d 0 false [(1, true), (1, false)] = [(1, false), (Equiv.swap 1 2, true)] := by
  decide

/-- A braid word is read from its last letter, the lowest crossing, to its first. -/
theorem wordRow_two (a b c : G × ι) :
    wordRow d (n := 3) [(0, true), (1, true)] [a, b, c] =
      [(strandDegree d a * (strandDegree d b * c.1), c.2), a, b] := by
  simp [wordRow, crossRow, strandDegree, mul_assoc]

/-- One crossing on two strands returns its labels exactly when the two slots carry the same
group element and the degree is trivial: the framing longitude of the unknot is the degree. -/
theorem wordRow_kink_iff (h₀ h₁ : G) (c : ι) :
    wordRow d (n := 2) [(0, true)] [(h₀, c), (h₁, c)] = [(h₀, c), (h₁, c)] ↔
      h₀ = h₁ ∧ d c = 1 := by
  simp only [wordRow, crossRow, strandDegree, Fin.val_zero, List.cons.injEq, Prod.mk.injEq,
    and_true]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨rfl, ?_⟩
    simpa using h
  · rintro ⟨rfl, h⟩
    exact ⟨by simp [h], rfl⟩

end Rows

/-- A Hopf link as the closure of a braid. -/
abbrev hopfWord : List (Fin (2 - 1) × Bool) :=
  [(0, true), (0, true)]

/-- A crossing of two strands followed by its inverse. -/
abbrev unlinkWord : List (Fin (2 - 1) × Bool) :=
  [(0, false), (0, true)]

/-- The labels `t` of the slots return to themselves along the closed braid `w` whose components
have the degrees `d`. -/
abbrev Returns {G : Type w'} [Group G] {n : ℕ} (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
    (d : Component w → G) : Prop :=
  wordRow d w (slotRow w t) = slotRow w t

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **The side of the trace.**  In a spherical category, in particular in every `G`-modular one,
the closure may as well be taken with the right trace. -/
theorem colouredBraidTrace_eq_rightTrace [IsSpherical C] (S : BraidedGCrossed k G C) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : Component w → G) (V : Component w → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace S w t d V hV ht = endScalar k (rightTrace
      (wordHom S d V hV w (slotRow w t) ≫ eqToHom (congrArg (rowObj S V) ht))) := by
  unfold colouredBraidTrace scalarTrace
  rw [IsSpherical.leftTrace_eq_rightTrace]

/-- In a `G`-modular category the side of the trace does not matter. -/
theorem colouredBraidTrace_eq_rightTrace_of_isGModular (S : BraidedGCrossed k G C)
    (hS : S.IsGModular) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : Component w → G) (V : Component w → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace S w t d V hV ht = endScalar k (rightTrace
      (wordHom S d V hV w (slotRow w t) ≫ eqToHom (congrArg (rowObj S V) ht))) :=
  have := hS.2.1
  colouredBraidTrace_eq_rightTrace S w t d V hV ht

/-- **The invariant is a scalar.**  In a `G`-modular category the trace of the closed braid is the
multiple of the identity of the unit object by the invariant, which is no default value. -/
theorem colouredBraidTrace_smul_id {S : BraidedGCrossed k G C} (hS : S.IsGModular) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : Component w → G) (V : Component w → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace S w t d V hV ht • 𝟙 (𝟙_ C) = leftTrace
      (wordHom S d V hV w (slotRow w t) ≫ eqToHom (congrArg (rowObj S V) ht)) :=
  endScalar_smul_id_eq hS.1.unit_end _

/-- The empty link has the dimension of the unit object. -/
theorem colouredBraidTrace_empty (S : BraidedGCrossed k G C) (t : Fin 0 → G)
    (d : Component ([] : List (Fin (0 - 1) × Bool)) → G)
    (V : Component ([] : List (Fin (0 - 1) × Bool)) → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d [] (slotRow [] t) = slotRow [] t) :
    colouredBraidTrace S [] t d V hV ht = scalarDim k (𝟙_ C) := by
  unfold colouredBraidTrace
  change scalarTrace k (𝟙 (𝟙_ C) ≫ eqToHom rfl) = _
  rw [eqToHom_refl, Category.comp_id]
  rfl

end General

section TrivialAction

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (γ : Grading G C)
  (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X) {ι : Type}
  (d : ι → G) (X : C)

/-- With trivial action and one colour the object of a row is a tensor power. -/
theorem rowObj_ofBraided : ∀ r : List (G × ι),
    rowObj (BraidedGCrossed.ofBraided k γ hγ) (fun _ => X) r = BraidRep.tensorPow X r.length
  | [] => rfl
  | _ :: r => congrArg (X ⊗ ·) (rowObj_ofBraided r)

/-- With trivial action and one colour a crossing is a generator of the braid representation. -/
theorem crossHom_ofBraided (hV : ∀ c, γ.component (d c) X) : ∀ (m : ℕ) (i : Fin m) (e : Bool)
    (r : List (G × ι)), r.length = m + 1 →
    HEq (crossHom (BraidedGCrossed.ofBraided k γ hγ) d (fun _ => X) hV i.val e r)
      (bif e then (BraidRep.gen X m i).hom else (BraidRep.gen X m i).inv)
  | 0, i, _, _, _ => i.elim0
  | m + 1, i, e, a :: b :: r, h => by
    have hr : r.length = m := by simpa using h
    subst hr
    induction i using Fin.cases with
    | zero =>
      have key : ∀ (R : C), R = BraidRep.tensorPow X r.length →
          HEq ((α_ X X R).inv ≫ (bif e then (β_ X X).hom else (β_ X X).inv) ▷ R ≫
              (α_ X X R).hom)
            (bif e then (BraidRep.gen X (r.length + 1) 0).hom
              else (BraidRep.gen X (r.length + 1) 0).inv) := by
        rintro R rfl
        cases e
        · refine heq_of_eq ?_
          change _ = (BraidRep.braidFirst X _).inv
          simp [BraidRep.braidFirst]
        · exact HEq.rfl
      refine HEq.trans ?_ (key _ (rowObj_ofBraided (k := k) γ hγ X r))
      cases e
      · refine heq_of_eq ?_
        change (α_ X X _).inv ≫ ((eqToHom rfl ≫ 𝟙 X) ▷ X ≫ (β_ X X).inv) ▷ _ ≫
          (α_ X X _).hom = _
        simp
      · refine heq_of_eq ?_
        change (α_ X X _).inv ≫ ((β_ X X).hom ≫ 𝟙 X ▷ X) ▷ _ ≫ (α_ X X _).hom = _
        simp
    | succ i =>
      have ih := crossHom_ofBraided hV r.length i e (b :: r) (by simp)
      have hA := rowObj_ofBraided (k := k) γ hγ X (b :: r)
      have hB := (rowObj_ofBraided (k := k) γ hγ X (crossRow d i.val e (b :: r))).trans
        (congrArg (BraidRep.tensorPow X) (length_crossRow d i.val e (b :: r)))
      cases e <;> exact whiskerLeft_heq X hA hB ih
  | _ + 1, _, _, [], h => absurd h (by simp)
  | _ + 1, _, _, [_], h => absurd h (by simp)

/-- With trivial action and one colour the morphism of a word is the braid acting on the tensor
power. -/
theorem wordHom_ofBraided (hV : ∀ c, γ.component (d c) X) {m : ℕ} :
    ∀ (w : List (Fin (m + 1 - 1) × Bool)) (r : List (G × ι)), r.length = m + 1 →
      HEq (wordHom (BraidedGCrossed.ofBraided k γ hγ) d (fun _ => X) hV w r)
        (BraidRep.rep X (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))).hom
  | [], r, h => by
    have h1 : (FreeGroup.mk [] : FreeGroup (Fin (m + 1 - 1))) = 1 := rfl
    rw [h1, map_one, map_one]
    have hA := (rowObj_ofBraided (k := k) γ hγ X r).trans (congrArg (BraidRep.tensorPow X) h)
    change HEq (𝟙 (rowObj (BraidedGCrossed.ofBraided k γ hγ) (fun _ => X) r)) (𝟙 _)
    rw [hA]
  | (i, e) :: w, r, h => by
    have h1 : (FreeGroup.mk ((i, e) :: w) : FreeGroup (Fin (m + 1 - 1))) =
        FreeGroup.mk [(i, e)] * FreeGroup.mk w := rfl
    have h2 : (BraidRep.rep X (m + 1) (Braid.BraidGroup.mk (m + 1)
        (FreeGroup.mk [(i, e)]))).hom =
        (bif e then (BraidRep.gen X m i).hom else (BraidRep.gen X m i).inv) := by
      cases e
      · have h2 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (m + 1 - 1))) =
          (FreeGroup.of i)⁻¹ := rfl
        rw [h2, map_inv, map_inv, Braid.BraidGroup.mk_of, BraidRep.rep_σ X m i]
        rfl
      · have h2 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (m + 1 - 1))) = FreeGroup.of i := rfl
        rw [h2, Braid.BraidGroup.mk_of, BraidRep.rep_σ X m i]
        rfl
    have hw := (length_wordRow d w r).trans h
    rw [h1, map_mul, map_mul]
    refine comp_heq ?_ ?_ ?_ (wordHom_ofBraided hV w r h) ?_
    · exact (rowObj_ofBraided (k := k) γ hγ X r).trans (congrArg (BraidRep.tensorPow X) h)
    · exact (rowObj_ofBraided (k := k) γ hγ X _).trans (congrArg (BraidRep.tensorPow X) hw)
    · exact (rowObj_ofBraided (k := k) γ hγ X _).trans
        (congrArg (BraidRep.tensorPow X) ((length_wordRow d ((i, e) :: w) r).trans h))
    · rw [h2]
      exact crossHom_ofBraided γ hγ d X hV m i e _ hw

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **Comparison.**  For a braided category with trivial action and one colour `X` the invariant
is the trace of the braid in its representation on the tensor power of `X`, as for the
Reshetikhin-Turaev invariant. -/
theorem colouredBraidTrace_ofBraided {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (t : Fin (m + 1) → G) (d : Component w → G) (hV : ∀ c, γ.component (d c) X)
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace (BraidedGCrossed.ofBraided k γ hγ) w t d (fun _ => X) hV ht =
      scalarTrace k (BraidRep.rep X (m + 1)
        (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))).hom := by
  have congr_trace : ∀ {A B : C} (f : A ⟶ A) (g : B ⟶ B), A = B → HEq f g →
      scalarTrace k f = scalarTrace k g := by
    rintro A B f g rfl h
    rw [eq_of_heq h]
  have hl : (slotRow w t).length = m + 1 := List.length_ofFn
  refine congr_trace _ _ ((rowObj_ofBraided (k := k) γ hγ X _).trans
    (congrArg (BraidRep.tensorPow X) hl)) ?_
  refine HEq.trans ?_ (wordHom_ofBraided (k := k) γ hγ d X hV w (slotRow w t) hl)
  exact comp_eqToHom_heq _ _

end TrivialAction

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G]
  (deg : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
  (hd : ∀ (g : G) (a : A), deg (Φ g a) = g * deg a * g⁻¹)
  (hP : ∀ a b : A, Φ (deg a) b * a = a * b)
  (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (deg a') b) * c a' b)
  (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) (χ : A →* kˣ)

/-- The trace of a scalar at a line is the scalar divided by the pivotal character. -/
theorem scalarTrace_line {X : PointedSkel k A} (f : X ⟶ X) :
    @scalarTrace _ _ _ _ k _ _ _ (PointedSkel.charPivotal χ) X f = ((χ X.as)⁻¹ : kˣ) * f.1 := by
  let := PointedSkel.charPivotal χ
  have h : leftTrace f = ((((χ X.as)⁻¹ : kˣ) : k) * f.1) • 𝟙 (𝟙_ (PointedSkel k A)) := by
    refine PointedSkel.hom_ext ?_
    rw [PointedSkel.leftTrace_val]
    simp [PointedSkel.charPivotal_inv_val]
  unfold scalarTrace
  rw [h]
  exact endScalar_smul_id k (PointedSkel.id_ne_zero _) _

variable {n : ℕ} (t : Fin n → G)

/-- A morphism of two factors, moved to the first two of three, keeps its scalar. -/
theorem reassociate_val {X Y X' Y' R : PointedSkel k A} (f : X ⊗ Y ⟶ X' ⊗ Y') :
    ((α_ X Y R).inv ≫ f ▷ R ≫ (α_ X' Y' R).hom).1 = f.1 := by
  simp

/-- The scalar of a positive crossing is that of the braiding of the strand on the left with
the strand on the right. -/
theorem crossHom_val_pos {ι : Type} (V : ι → PointedSkel k A) (a b : G × ι) (r : List (G × ι))
    (hV : ∀ i, (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).grading.component (deg (V i).as) (V
      i)) :
    (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => deg (V i).as) V hV 0 true
      (a :: b :: r)).1 =
      (c (Φ a.1 (V a.2).as) (Φ b.1 (V b.2).as) : k) := by
  refine (reassociate_val _).trans ?_
  refine (PointedSkel.comp_val _ _).trans ?_
  refine (congrArg (_ * ·) ((PointedSkel.whiskerRight_val _ _).trans rfl)).trans (mul_one _)

/-- The scalar of a negative crossing is the inverse of that of the braiding of the strand on the
right with the moved strand. -/
theorem crossHom_val_neg {ι : Type} (V : ι → PointedSkel k A) (a b : G × ι) (r : List (G × ι))
    (hV : ∀ i, (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).grading.component (deg (V i).as) (V
      i)) :
    (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => deg (V i).as) V hV 0 false
      (a :: b :: r)).1 =
      ((c (Φ b.1 (V b.2).as)
        (Φ ((strandDegree (fun i => deg (V i).as) b)⁻¹ * a.1) (V a.2).as))⁻¹ : kˣ) := by
  refine (reassociate_val _).trans ?_
  refine (PointedSkel.comp_val _ _).trans ?_
  refine (congrArg (· * _) ?_).trans (one_mul _)
  refine (PointedSkel.whiskerRight_val _ _).trans ((PointedSkel.comp_val _ _).trans ?_)
  refine (congrArg (· * _) (PointedSkel.eqToHom_val _)).trans ((one_mul _).trans ?_)
  exact (congrArg Units.val inv_one).trans Units.val_one

/-- The unknot with framing `0`, in any degree and moved by any group element, has the dimension
of its colour. -/
theorem colouredBraidTrace_unknot (t₀ : G) (a : A)
    (ht : wordRow (fun _ => deg a) ([] : List (Fin (1 - 1) × Bool))
        (slotRow [] fun _ => t₀) = slotRow [] fun _ => t₀) :
    letI := PointedSkel.charPivotal χ
    colouredBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) ([] : List (Fin (1 - 1) ×
        Bool)) (fun _ => t₀) (fun _ => deg a)
      (fun _ => ⟨a⟩) (fun _ => rfl) ht = ((χ (Φ t₀ a))⁻¹ : kˣ) := by
  let := PointedSkel.charPivotal χ
  unfold colouredBraidTrace
  rw [scalarTrace_line]
  rw [PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  change ((χ (Φ t₀ a * 1))⁻¹ : kˣ) * (1 : k) = _
  simp

/-- The unknot with framing `1` has the braiding scalar of its colour times the square of its
dimension, also when the action moves the colour. -/
theorem colouredBraidTrace_kink (t₀ : G) (a : A)
    (ht : wordRow (fun _ => deg a) ([(0, true)] : List (Fin (2 - 1) × Bool))
        (slotRow _ fun _ => t₀) = slotRow _ fun _ => t₀) :
    letI := PointedSkel.charPivotal χ
    colouredBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) ([(0, true)] : List (Fin (2
        - 1) × Bool)) (fun _ => t₀)
      (fun _ => deg a) (fun _ => ⟨a⟩) (fun _ => rfl) ht =
        ((χ (Φ t₀ a))⁻¹ : kˣ) * ((χ (Φ t₀ a))⁻¹ : kˣ) * (c a a : k) := by
  let := PointedSkel.charPivotal χ
  unfold colouredBraidTrace
  rw [scalarTrace_line]
  rw [PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  change ((χ (Φ t₀ a * (Φ t₀ a * 1)))⁻¹ : kˣ) * ((1 : k) * (crossHom (PointedSkel.crossed deg Φ c
      hd hP hc₁ hc₂ hc₃) (fun _ => deg a)
    (fun _ => ⟨a⟩) _ 0 true ((t₀, _) :: (t₀, _) :: [])).1) = _
  refine (congrArg (_ * ·) ((one_mul _).trans (crossHom_val_pos deg Φ c hd hP hc₁ hc₂ hc₃
    (fun _ => ⟨a⟩) _ _ [] _))).trans ?_
  simp [hc₃]

/-- The unknot with framing `-1` has the inverse scalar. -/
theorem colouredBraidTrace_negKink (t₀ : G) (a : A) (ha : deg a = 1)
    (ht : wordRow (fun _ => deg a) ([(0, false)] : List (Fin (2 - 1) × Bool))
        (slotRow _ fun _ => t₀) = slotRow _ fun _ => t₀) :
    letI := PointedSkel.charPivotal χ
    colouredBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) ([(0, false)] : List (Fin (2
        - 1) × Bool)) (fun _ => t₀)
      (fun _ => deg a) (fun _ => ⟨a⟩) (fun _ => rfl) ht =
        ((χ (Φ t₀ a))⁻¹ : kˣ) * ((χ (Φ t₀ a))⁻¹ : kˣ) * ((c a a)⁻¹ : kˣ) := by
  let := PointedSkel.charPivotal χ
  unfold colouredBraidTrace
  rw [scalarTrace_line]
  rw [PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  change ((χ (Φ t₀ a * (Φ t₀ a * 1)))⁻¹ : kˣ) * ((1 : k) * (crossHom (PointedSkel.crossed deg Φ c
      hd hP hc₁ hc₂ hc₃) (fun _ => deg a)
    (fun _ => ⟨a⟩) _ 0 false ((t₀, _) :: (t₀, _) :: [])).1) = _
  refine (congrArg (_ * ·) ((one_mul _).trans (crossHom_val_neg deg Φ c hd hP hc₁ hc₂ hc₃
    (fun _ => ⟨a⟩) _ _ [] _))).trans ?_
  simp [hc₃, strandDegree, ha]

/-- The Hopf link with both framings `0` has the scalars of the two braidings of its colours, the
first colour passing first over the second. -/
theorem colouredBraidTrace_hopf (a b : A) (ha : deg a = 1) (t₀ t₁ : G)
    (col : Component hopfWord → A) (h₀ : col (Component.mk _ 0) = a)
    (h₁ : col (Component.mk _ 1) = b) (ht : Returns hopfWord ![t₀, t₁] fun i => deg (col i)) :
    letI := PointedSkel.charPivotal χ
    colouredBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) hopfWord ![t₀, t₁]
      (fun i => deg (col i)) (fun i => ⟨col i⟩) (fun _ => rfl) ht =
        ((χ (Φ t₀ a * Φ t₁ b))⁻¹ : kˣ) *
          ((c (Φ t₀ a) (Φ t₁ b) : k) * (c (Φ t₁ b) (Φ t₀ a) : k)) := by
  let := PointedSkel.charPivotal χ
  unfold colouredBraidTrace
  rw [scalarTrace_line]
  rw [PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  change ((χ (Φ t₀ (col (Component.mk _ 0)) * (Φ t₁ (col (Component.mk _ 1)) * 1)))⁻¹ : kˣ) *
    ((1 : k) * (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => deg (col i))
      (fun i => ⟨col i⟩) _ 0 true
        ((t₀, Component.mk _ 0) :: (t₁, Component.mk _ 1) :: [])).1 *
      (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => deg (col i)) (fun i =>
        ⟨col i⟩) _ 0 true
        ((strandDegree (fun i => deg (col i)) (t₀, Component.mk _ 0) * t₁, Component.mk _ 1) ::
          (t₀, Component.mk _ 0) :: [])).1) = _
  refine (congrArg (_ * ·) (congrArg₂ (· * ·)
    ((one_mul _).trans (crossHom_val_pos deg Φ c hd hP hc₁ hc₂ hc₃
      (fun i => ⟨col i⟩) _ _ [] _))
    (crossHom_val_pos deg Φ c hd hP hc₁ hc₂ hc₃ (fun i => ⟨col i⟩) _ _ [] _))).trans ?_
  simp [h₀, h₁, ha, strandDegree]

/-- A crossing followed by its inverse gives two unlinked unknots, in any degrees. -/
theorem colouredBraidTrace_unlink (t₀ t₁ : G)
    (col : Component unlinkWord → A)
    (ht : Returns unlinkWord ![t₀, t₁] fun i => deg (col i)) :
    letI := PointedSkel.charPivotal χ
    colouredBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) unlinkWord ![t₀, t₁]
      (fun i => deg (col i)) (fun i => ⟨col i⟩) (fun _ => rfl) ht =
        ((χ (Φ t₀ (col (Component.mk _ 0))))⁻¹ : kˣ) *
          ((χ (Φ t₁ (col (Component.mk _ 1))))⁻¹ : kˣ) := by
  let := PointedSkel.charPivotal χ
  unfold colouredBraidTrace
  rw [scalarTrace_line]
  rw [PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  change ((χ (Φ t₀ (col (Component.mk _ 0)) * (Φ t₁ (col (Component.mk _ 1)) * 1)))⁻¹ : kˣ) *
    ((1 : k) * (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => deg (col i))
      (fun i => ⟨col i⟩) _ 0 true
        ((t₀, Component.mk _ 0) :: (t₁, Component.mk _ 1) :: [])).1 *
      (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => deg (col i)) (fun i =>
        ⟨col i⟩) _ 0 false
        ((strandDegree (fun i => deg (col i)) (t₀, Component.mk _ 0) * t₁, Component.mk _ 1) ::
          (t₀, Component.mk _ 0) :: [])).1) = _
  refine (congrArg (_ * ·) (congrArg₂ (· * ·)
    ((one_mul _).trans (crossHom_val_pos deg Φ c hd hP hc₁ hc₂ hc₃
      (fun i => ⟨col i⟩) _ _ [] _))
    (crossHom_val_neg deg Φ c hd hP hc₁ hc₂ hc₃ (fun i => ⟨col i⟩) _ _ [] _))).trans ?_
  simp [mul_comm]

/-- The Gauss sums of a family of lines of degree `1`: the inverse braiding scalar enters `Δ₋`. -/
theorem neutralGaussSum_lines {N : ℕ} (I : Fin N → PointedSkel k A)
    (hI : ∀ i, (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).grading.component 1 (I i)) (positive
      : Bool) :
    letI := PointedSkel.charPivotal χ
    neutralGaussSum (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) I hI positive = ∑ i, ((χ (I
        i).as)⁻¹ : kˣ) *
      (((χ ((I i).as * (I i).as))⁻¹ : kˣ) *
        (((c (I i).as (I i).as) ^ (bif positive then (1 : ℤ) else -1) : kˣ) : k)) := by
  let := PointedSkel.charPivotal χ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PointedSkel.scalarDim_eq, PointedSkel.charPivotal_inv_val, scalarTrace_line]
  refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
  have hu : ∀ Y, ((PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).action.unitIso.hom.app Y).1 = 1
      := fun Y => by
    have h := congrArg Subtype.val ((PointedSkel.crossed deg Φ c hd hP hc₁ hc₂
        hc₃).action.map_unitIso_hom_app Y)
    rw [NatTrans.comp_app, GroupAction.congrIso_hom_app] at h
    exact h.trans ((congrArg (_ * ·) (PointedSkel.eqToHom_val _)).trans (mul_one _))
  have hu' : ((PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).action.unitIso.inv.app (I i)).1 = 1
      := by
    have h := congrArg Subtype.val ((PointedSkel.crossed deg Φ c hd hP hc₁ hc₂
        hc₃).action.unitIso.hom_inv_id_app (I i))
    rw [PointedSkel.comp_val, hu, one_mul] at h
    exact h
  cases positive
  · change (((PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).action.unitIso.inv.app (I i)).1) * ((c
      (I i).as (I i).as)⁻¹ : kˣ) = _
    simp [hu']
  · rw [BraidedGCrossed.trivialBraiding_hom]
    change (c (I i).as (I i).as : k) * ((PointedSkel.crossed deg Φ c hd hP hc₁ hc₂
        hc₃).action.unitIso.hom.app (I i)).1 = _
    simp [hu]

/-- The unknot with framing `0` has the value `D⁻²` times the sum of the squared dimensions. -/
theorem xSurgeryValue_unknot (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → PointedSkel k A)
    (hR : ∀ a i, (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).grading.component a (R a i))
    (ht : wordRow (fun _ => (1 : G)) ([] : List (Fin (1 - 1) × Bool))
        (slotRow [] fun _ => (1 : G)) = slotRow [] fun _ => 1) :
    letI := PointedSkel.charPivotal χ
    xSurgeryValue k (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) D N R hR ([] : List (Fin (1 -
        1) × Bool)) (fun _ => 1) (fun _ => 1) ht =
      D ^ (-2 : ℤ) * ∑ i, scalarDim k (R 1 i) ^ 2 := by
  let := PointedSkel.charPivotal χ
  have : Unique (Component ([] : List (Fin (1 - 1) × Bool))) :=
    ⟨⟨Component.mk _ 0⟩, by decide⟩
  have hσ : ReshetikhinTuraev.braidClosureValue.signature ([] : List (Fin (1 - 1) × Bool)) = 0 :=
    ReshetikhinTuraev.signature_linkingMatrix_nil_one
  unfold xSurgeryValue
  rw [hσ, ReshetikhinTuraev.card_component_nil_one]
  norm_num
  refine Or.inl (Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun l => ?_)
  rw [sq]
  refine congrArg (_ * ·) ?_
  unfold colouredBraidTrace
  rw [scalarTrace_line, PointedSkel.scalarDim_eq, PointedSkel.charPivotal_inv_val]
  rw [PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  change ((χ (Φ 1 (R 1 (l (Component.mk _ 0))).as * 1))⁻¹ : kˣ) * (1 : k) = _
  rw [Unique.eq_default (Component.mk ([] : List (Fin (1 - 1) × Bool)) 0)]
  simp

/-- The unknot with framing `1` has the value `Δ₋ D⁻³` times `Δ₊`. -/
theorem xSurgeryValue_kink (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → PointedSkel k A)
    (hR : ∀ a i, (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).grading.component a (R a i))
    (ht : wordRow (fun _ => (1 : G)) ([(0, true)] : List (Fin (2 - 1) × Bool))
        (slotRow _ fun _ => (1 : G)) = slotRow _ fun _ => 1) :
    letI := PointedSkel.charPivotal χ
    xSurgeryValue k (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) D N R hR ([(0, true)] : List
        (Fin (2 - 1) × Bool)) (fun _ => 1)
        (fun _ => 1) ht =
      neutralGaussSum (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (R 1) (hR 1) false * D ^ (-3
          : ℤ) *
        neutralGaussSum (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (R 1) (hR 1) true := by
  let := PointedSkel.charPivotal χ
  have : Unique (Component ([(0, true)] : List (Fin (2 - 1) × Bool))) :=
    ⟨⟨Component.mk _ 0⟩, by decide⟩
  have hσ : ReshetikhinTuraev.braidClosureValue.signature
      ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 :=
    ReshetikhinTuraev.signature_linkingMatrix_pos_kink
  unfold xSurgeryValue
  rw [hσ, ReshetikhinTuraev.card_component_pos_kink, zpow_one, neutralGaussSum_lines _ _ _ _ _ _ _
      _ χ
    (R 1) (hR 1) true]
  norm_num
  refine Or.inl (Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun l => ?_)
  rw [PointedSkel.scalarDim_eq, PointedSkel.charPivotal_inv_val]
  refine congrArg₂ (· * ·) (by simp) ?_
  unfold colouredBraidTrace
  rw [scalarTrace_line]
  rw [PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]
  have hdeg : (fun _ : Component ([(0, true)] : List (Fin (2 - 1) × Bool)) => (1 : G)) =
      fun i => deg (R 1 (l i)).as := funext fun i => (hR 1 (l i)).symm
  change ((χ (Φ 1 (R 1 (l (Component.mk _ 0))).as *
      (Φ 1 (R 1 (l (Component.mk _ 1))).as * 1)))⁻¹ : kˣ) *
    ((1 : k) * (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun _ => (1 : G)) (fun i
      => R 1 (l i)) _ 0 true
      ((1, Component.mk _ 0) :: (1, Component.mk _ 1) :: [])).1) = _
  have hval : ∀ (d : Component ([(0, true)] : List (Fin (2 - 1) × Bool)) → G)
      (hV : ∀ i, (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃).grading.component (d i) (R 1 (l
        i))) (_ : d = fun i => deg (R 1 (l i)).as),
      (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) d (fun i => R 1 (l i)) hV 0 true
        ((1, Component.mk _ 0) :: (1, Component.mk _ 1) :: [])).1 =
          (c (Φ 1 (R 1 (l (Component.mk _ 0))).as) (Φ 1 (R 1 (l (Component.mk _ 1))).as) : k) := by
    rintro d hV rfl
    exact crossHom_val_pos deg Φ c hd hP hc₁ hc₂ hc₃ _ _ _ [] _
  refine (congrArg (_ * ·) ((one_mul _).trans (hval _ _ hdeg))).trans ?_
  have h1 : Component.mk ([(0, true)] : List (Fin (2 - 1) × Bool)) 1 = Component.mk _ 0 := by
    decide
  rw [h1, Unique.eq_default (Component.mk ([(0, true)] : List (Fin (2 - 1) × Bool)) 0)]
  simp

end Pointed

section Modular

/-- In a modular category over an algebraically closed field the Gauss sums multiply to the sum
of the squared dimensions, so a rank is not zero. -/
theorem neutralGaussSum_mul {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    {S : BraidedGCrossed k G C} (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) {N : ℕ}
    {I : Fin N → C} (hI : S.grading.IsRepresentativeSimples k 1 I) :
    neutralGaussSum S I hI.mem true * neutralGaussSum S I hI.mem false = D ^ 2 ∧ D ≠ 0 := by
  obtain ⟨hmul, hne⟩ := GModular.sum_mul_sum_curl hS hI
  have hsq := (isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD N I hI
  exact ⟨hmul.trans hsq.symm, fun h => hne (by rw [← hsq, h]; simp)⟩

end Modular

/-- The 3-sphere. -/
abbrev sphereThree : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

section Loop

open scoped Manifold

/-- The loop of the slot `a` starts and ends on the viewer's side, passes left of the slot, then
beyond it, then right of it: once clockwise. -/
theorem slotLoop_values (a : ℕ) :
    slotLoop a 0 = -Complex.I ∧ slotLoop a (1 / 3) = (a : ℂ) - 1 / 4 * Complex.I ∧
      slotLoop a (5 / 12) = (a : ℂ) - 1 / 4 ∧ slotLoop a (1 / 2) = (a : ℂ) + 1 / 4 * Complex.I ∧
      slotLoop a (7 / 12) = (a : ℂ) + 1 / 4 ∧ slotLoop a 1 = -Complex.I := by
  have e : ∀ x : ℝ, Complex.exp (-((x : ℂ) * Complex.I)) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := fun x => by
    rw [← neg_mul, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [slotLoop]
  · norm_num [slotLoop]
    ring
  · norm_num [slotLoop]
    rw [show (2 * (Real.pi : ℂ) * (1 / 4)) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, e]
    simp
    linear_combination (-(1 / 4) : ℂ) * Complex.I_mul_I
  · norm_num [slotLoop]
    rw [show (2 * (Real.pi : ℂ) * (1 / 2)) = ((Real.pi : ℝ) : ℂ) by ring, e]
    simp
  · norm_num [slotLoop]
    rw [show (2 * (Real.pi : ℂ) * (3 / 4)) = ((Real.pi + Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, e]
    simp [Real.cos_add, Real.sin_add]
    linear_combination (-(1 / 4) : ℂ) * Complex.I_mul_I
  · norm_num [slotLoop]

/-- **The orientation of the meridian.**  Around the strand of the closed braid on one strand,
which runs with increasing angle, the middle part of the loop of the slot `0` is a circle of
linking number `+1` with the strand: `v ↦ L₁ v` for `v` from `-π/2` to `3π/2`. -/
theorem slotLoop_linkingNumber :
    let L := (Knot.HopfChainWitness.pair 0 (1 / 4) (by norm_num) (by norm_num)).reorient
      ![false, true]
    L 0 = Knot.unknot 0 ∧ L.linkingNumber 0 1 = 1 ∧
      ∀ v ∈ Set.Icc (-(Real.pi / 2)) (3 * Real.pi / 2),
        Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos 1
          (slotLoop 0 (1 / 3 + (v + Real.pi / 2) / (6 * Real.pi)))) 0 = L 1 v := by
  intro L
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · funext t
    simp [L, Knot.HopfChainWitness.pair, Knot.HopfChainWitness.pairCurve, Knot.unknot,
      Knot.Link.flip]
  · rw [Knot.Link.linkingNumber_of_ne _ (by decide), Knot.Link.linkingIntegral_reorient,
      (Knot.HopfChainWitness.pair_isotopic_hopfLink _ _ _).linkingIntegral_eq (by decide),
      Knot.linkingIntegral_hopfLink (by decide)]
    simp [round]
  · have hπ := Real.pi_pos
    have hs : 1 / 3 + (v + Real.pi / 2) / (6 * Real.pi) ≤ 2 / 3 := by
      have : (v + Real.pi / 2) / (6 * Real.pi) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hv.2]
      linarith
    have hs' : 0 ≤ (v + Real.pi / 2) / (6 * Real.pi) :=
      div_nonneg (by linarith [hv.1]) (by positivity)
    have harg : 2 * Real.pi * (3 * (1 / 3 + (v + Real.pi / 2) / (6 * Real.pi)) - 1) =
        v + Real.pi / 2 := by
      field_simp
      ring
    rw [slotLoop]
    rcases eq_or_lt_of_le hs' with h0 | h0
    · have hv0 : v = -(Real.pi / 2) := by
        have := h0.symm
        rw [div_eq_zero_iff] at this
        rcases this with h | h <;> linarith
      rw [if_pos (by linarith)]
      subst hv0
      ext i
      fin_cases i <;>
        simp [L, Knot.HopfChainWitness.pair, Knot.HopfChainWitness.pairCurve, Knot.Link.flip,
          Knot.HopfChainWitness.meridian, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos]
      all_goals norm_num
    · have hexp : Complex.exp (-(((v + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
          -(Real.sin v : ℂ) - (Real.cos v : ℂ) * Complex.I := by
        rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two,
          Real.sin_add_pi_div_two]
        push_cast
        ring
      rw [if_neg (by linarith), if_pos hs, harg, hexp]
      ext i
      fin_cases i <;>
        simp [L, Knot.HopfChainWitness.pair, Knot.HopfChainWitness.pairCurve, Knot.Link.flip,
          Knot.HopfChainWitness.meridian, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos,
          -Complex.ofReal_sin, -Complex.ofReal_cos]

end Loop

section Presentation

open scoped Manifold ContDiff

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The empty link of three-space. -/
def emptyLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- The empty braid presents the 3-sphere with any map. -/
theorem isXBraidSurgery_empty (g : C(sphereThree, X)) :
    IsXBraidSurgery φ ([] : List (Fin (0 - 1) × Bool)) (fun i => i.elim0)
      (fun c => Quotient.liftOn' c (fun i => i.elim0) fun i => i.elim0)
      (Manifold.sphereOrientation 3) g := by
  refine ⟨rfl, 0, fun i => i.elim0, emptyLink, ?_⟩
  have h : emptyLink.toSphere = CGP.emptyLink := Knot.Link.ext fun i => i.elim0
  rw [h]
  exact ⟨CGP.emptyTube, id, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
    CGP.isSurgeryMap_id_emptyTube, g, ContinuousMap.Homotopic.refl g, fun i => i.elim0⟩

variable {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A presentation depends on the map up to homotopy. -/
theorem isXBraidSurgery_congr {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
    {d : Component w → G} {g g₂ : C(M, X)} (h : IsXBraidSurgery φ w t d o g)
    (hg : g.Homotopic g₂) : IsXBraidSurgery φ w t d o g₂ := by
  obtain ⟨ht, m, f, L, T, σ, hL, hT, hσ, g', hg', hmer⟩ := h
  exact ⟨ht, m, f, L, T, σ, hL, hT, hσ, g', hg.symm.trans hg', hmer⟩

/-- A kink of non-trivial degree presents nothing. -/
theorem not_isXBraidSurgery_kink (t : Fin 2 → G) (a : G) (ha : a ≠ 1) (g : C(M, X)) :
    ¬ IsXBraidSurgery φ ([(0, true)] : List (Fin (2 - 1) × Bool)) t (fun _ => a) o g := fun h => by
  have hc : Component.mk ([(0, true)] : List (Fin (2 - 1) × Bool)) 1 = Component.mk _ 0 := by
    decide
  have h' := h.1
  have hrow : slotRow ([(0, true)] : List (Fin (2 - 1) × Bool)) t =
      [(t 0, Component.mk _ 0), (t 1, Component.mk _ 0)] := by
    simp [slotRow, List.ofFn_succ, hc]
  rw [hrow] at h'
  exact ha ((wordRow_kink_iff _ _ _ _).1 h').2

/-- What a braid on no strands presents is compact. -/
theorem compactSpace_of_isXBraidSurgery {w : List (Fin (0 - 1) × Bool)} {t : Fin 0 → G}
    {d : Component w → G} {g : C(M, X)} (h : IsXBraidSurgery φ w t d o g) : CompactSpace M := by
  obtain ⟨-, m, f, L, T, σ, -, -, hσ, -⟩ := h
  obtain rfl : m = 0 := by
    by_contra hm
    exact (f ⟨0, Nat.pos_of_ne_zero hm⟩).elim0
  obtain ⟨-, -, hh, r, s, hopen, -, -, -, -, hcover, -⟩ := hσ
  have hall : ∀ y : sphereThree, y ∈ L.toSphere.complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun i => i.elim0
  have : CompactSpace L.toSphere.complement :=
    isCompact_iff_compactSpace.1 (by
      rw [show ((L.toSphere.complement : TopologicalSpace.Opens sphereThree) : Set sphereThree) =
          Set.univ from
        Set.eq_univ_of_forall hall]
      exact isCompact_univ)
  refine ⟨?_⟩
  rw [← hcover, Set.iUnion_of_empty, Set.union_empty]
  exact isCompact_range hopen.continuous

end Presentation

section Unknot

open scoped Manifold ContDiff

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The loop of a slot is continuous. -/
theorem continuous_slotLoop (a : ℕ) : Continuous (slotLoop a) := by
  refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · fun_prop
  · fun_prop
  · fun_prop
  · rintro s rfl
    norm_num
    rw [show Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 from
      Complex.exp_eq_one_iff.2 ⟨-1, by push_cast; ring⟩]
    ring
  · rintro s rfl
    norm_num
    ring

/-- The loop of the slot `0` stays off the slot and left of the axis. -/
theorem slotLoop_zero_mem (s : ℝ) : slotLoop 0 s ∈ {z : ℂ | z ≠ 0 ∧ z.re < 1} := by
  unfold slotLoop
  split_ifs with h1 h2
  · refine ⟨fun h => ?_, by simp⟩
    have := congrArg Complex.im h
    simp at this
    linarith
  · have hn : ‖((0 : ℕ) : ℂ) - 1 / 4 * Complex.I *
        Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * Complex.I))‖ = 1 / 4 := by
      rw [Nat.cast_zero, zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_I, ← neg_mul,
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      norm_num
    exact ⟨fun h => by rw [h, norm_zero] at hn; norm_num at hn,
      lt_of_le_of_lt (Complex.re_le_norm _) (hn.trans_lt (by norm_num))⟩
  · refine ⟨fun h => ?_, by simp⟩
    have := congrArg Complex.im h
    simp at this
    linarith

/-- **A presentation with a meridian of any degree.**  Some manifold is presented by the unknot
without crossings, with every map that sends a certain point to `x`: the degree of the knot is
the class of the image of its meridian. -/
theorem exists_isXBraidSurgery_unknot :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (b : M),
      ∀ {Y : Type v} [TopologicalSpace Y] {y : Y} {K : Type w'} [Group K]
        (ψ : FundamentalGroup.Concat Y y ≃* K) (g : C(M, Y)), g b = y →
        ∃ d, IsXBraidSurgery ψ ([] : List (Fin (1 - 1) × Bool)) (fun _ => 1) d o g := by
  obtain ⟨M, _, _, _, o, f, T, τ, hf, hlk, hτ, hc⟩ := UnknotMeridian.exists_isSurgeryMap 0
  refine ⟨M, inferInstance, inferInstance, inferInstance, o,
    τ (UnknotMeridian.pagePoint (slotLoop 0 0)), fun {Y} _ {y} {K} _ ψ g hg => ?_⟩
  have h1 : slotLoop 0 1 = slotLoop 0 0 :=
    (slotLoop_values 0).2.2.2.2.2.trans (slotLoop_values 0).1.symm
  let p : Path y y :=
    { toFun := fun s => g (τ (UnknotMeridian.pagePoint (slotLoop 0 (s : ℝ))))
      continuous_toFun := g.continuous.comp (hc.comp_continuous
        ((continuous_slotLoop 0).comp continuous_subtype_val) fun s => slotLoop_zero_mem _)
      source' := by simpa using hg
      target' := by simpa [h1] using hg }
  refine ⟨fun _ => ψ (FundamentalGroup.Concat.mk p), rfl, 1, f, Knot.unknot, T, τ, hf,
    fun c => (hlk c).trans (by rw [ReshetikhinTuraev.linkingMatrix_nil]; rfl), hτ, g,
    ContinuousMap.Homotopic.refl g, fun a => ⟨p, fun s => ?_, by simp [strandDegree]⟩⟩
  obtain rfl : a = 0 := Subsingleton.elim _ _
  rfl

variable {M : Type} [TopologicalSpace M]

/-- With a constant map the meridian of the unknot without crossings has the trivial degree. -/
theorem eq_one_of_isXBraidSurgery_unknot_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {t : Fin 1 → G}
    {d : Component ([] : List (Fin (1 - 1) × Bool)) → G}
    (h : IsXBraidSurgery φ ([] : List (Fin (1 - 1) × Bool)) t d o (ContinuousMap.const M x))
    (c : Component ([] : List (Fin (1 - 1) × Bool))) : d c = 1 := by
  obtain ⟨-, m, f, L, T, τ, hL, -, hτ, g', hg', hmer⟩ := h
  obtain ⟨a, rfl⟩ : ∃ a, Component.mk
    ([] : List (Fin (1 - 1) × Bool)) a = c := Quotient.exists_rep c
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain ⟨p, hp, hφ⟩ := hmer 0
  obtain ⟨c₀, -, hu⟩ := hL.1 0
  have hmin : Function.minimalPeriod
      (Braid.strandPerm ([] : List (Fin (1 - 1) × Bool))) (0 : Fin 1) = 1 := by
    rw [Braid.strandPerm_nil, Equiv.Perm.coe_one, Function.minimalPeriod_id]
  have hmem : ∀ z : ℂ, z ≠ 0 → z.re < 1 → UnknotMeridian.pagePoint z ∈ L.toSphere.complement := by
    intro z hz hre
    have hz' := UnknotMeridian.pagePoint_mem_complement hz hre
    rw [Knot.Link.mem_complement] at hz' ⊢
    intro i u e
    refine hz' 0 u (Eq.trans ?_ e)
    rw [Knot.Link.toSphere_apply, Knot.Link.toSphere_apply, hL.2 i u, Subsingleton.elim (f i) 0,
      hmin]
    simp [Knot.unknot, Knot.unknotCurve, Braid.ClosedBraid.cyl, Braid.ClosedBraid.strandPos,
      Braid.ClosedBraid.pagePos]
  let γ : C(unitInterval, M) :=
    ⟨fun s => τ (UnknotMeridian.pagePoint (slotLoop 0 (s : ℝ))),
      (hτ.continuousOn.comp UnknotMeridian.continuous_pagePoint.continuousOn
        fun z hz => hmem z hz.1 hz.2).comp_continuous
          ((continuous_slotLoop 0).comp continuous_subtype_val) fun s => slotLoop_zero_mem _⟩
  have hγ : γ 0 = γ 1 := congrArg (fun z => τ (UnknotMeridian.pagePoint z))
    ((slotLoop_values 0).1.trans (slotLoop_values 0).2.2.2.2.2.symm)
  rw [UnknotMeridian.mk_eq_one hg'.symm γ hγ p hp, map_one] at hφ
  simpa [strandDegree] using hφ.symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- What a labelled braid presents is given by surgery on the framed closure of the braid. -/
theorem isClosureSurgery_of_isXBraidSurgery {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {t : Fin n → G} {d : Component w → G} {g : C(M, X)} (h : IsXBraidSurgery φ w t d o g) :
    Braid.IsClosureSurgery w M o := by
  obtain ⟨-, m, f, L, T, τ, hL, hlk, hτ, -⟩ := h
  have hs := hτ.isOrientedDehnSurgery
  obtain ⟨e, g₀, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery
    (T := T) (k := 0) (o := o) hs
  refine ⟨m, ⟨L.toSphere, fun c => ReshetikhinTuraev.linkingMatrix w
    (Component.mk w (f c)) (Component.mk w (f c))⟩, fun c => Component.mk w (f c),
    ⟨f, L, hL, Knot.Link.IsotopicB.refl _, fun c => rfl, fun c => rfl⟩, inferInstance,
    T.twist 0, fun c => ?_, e, g₀, h1, h2, h3⟩
  rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 0 c, hlk c]
  simp

/-- The unknot without crossings presents only manifolds homeomorphic to `S¹ × S²`. -/
theorem nonempty_homeomorph_of_isXBraidSurgery_unknot {t : Fin 1 → G}
    {d : Component ([] : List (Fin (1 - 1) × Bool)) → G} {g : C(M, X)}
    (h : IsXBraidSurgery φ ([] : List (Fin (1 - 1) × Bool)) t d o g) :
    Nonempty (M ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨-, m, f, L, T, τ, hL, hlk, hτ, -⟩ := h
  obtain ⟨c₀, -, hu⟩ := hL.1 0
  have hm : ∀ c, c = c₀ := fun c => hu c (by simp only; rw [Subsingleton.elim (f c) 0])
  obtain rfl : m = 1 := by
    exact (Fintype.card_fin m).symm.trans (Fintype.card_eq_one_iff.2 ⟨c₀, hm⟩)
  have hLu : L = Knot.unknot := by
    refine Knot.Link.ext fun i u => ?_
    change L i u = Knot.unknot i u
    rw [hL.2 i u, Subsingleton.elim (f i) 0, Subsingleton.elim i 0,
      Braid.strandPerm_nil, Equiv.Perm.coe_one, Function.minimalPeriod_id]
    simp [Knot.unknot, Knot.unknotCurve, Braid.ClosedBraid.cyl, Braid.ClosedBraid.strandPos,
      Braid.ClosedBraid.pagePos]
  subst hLu
  have hs := hτ.isOrientedDehnSurgery
  obtain ⟨e, g₀, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery
    (T := T) (k := 0) (o := o) hs
  have hK : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o :=
    ⟨inferInstance, T.twist 0, fun c => by
      rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 0 c, hlk c,
        ReshetikhinTuraev.linkingMatrix_nil]
      simp, e, g₀, h1, h2, h3⟩
  have hP := Kirby.isSurgery_greatCircle_zero
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 2))
  rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere] at hP
  exact hK.nonempty_homeomorph hP

end Unknot

section Values

open scoped Manifold ContDiff

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (D : k)

/-- A rank and its negative are ranks together. -/
theorem isNeutralRank_neg : IsNeutralRank S (-D) ↔ IsNeutralRank S D := by
  simp [IsNeutralRank]

/-- The empty braid has the value `D⁻¹` times the dimension of the unit. -/
theorem xSurgeryValue_empty (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) (t : Fin 0 → G)
    (d : Component ([] : List (Fin (0 - 1) × Bool)) → G)
    (ht : wordRow d [] (slotRow [] t) = slotRow [] t) :
    xSurgeryValue k S D N R hR [] t d ht = D⁻¹ * scalarDim k (𝟙_ C) := by
  have h0 : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => Quotient.inductionOn' c fun i => i.elim0⟩
  have hσ : ReshetikhinTuraev.braidClosureValue.signature ([] : List (Fin (0 - 1) × Bool)) = 0 :=
    ReshetikhinTuraev.signature_linkingMatrix_nil_zero
  unfold xSurgeryValue
  rw [hσ, Fintype.card_eq_zero]
  simp only [zpow_zero, neg_zero, Nat.cast_zero, sub_zero, zero_sub, one_mul, zpow_neg_one,
    Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty]
  rw [colouredBraidTrace_empty]

variable {X : Type v} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The anomaly-free formula.**  When `Δ₋` is the chosen square root `D`, which for an anomaly
free category means that `D` is its canonical rank, the value is `D^(-m-1)` times the sum over
the colourings: the signature drops out. -/
theorem xSurgeryValue_of_gaussSum_eq (hD0 : D ≠ 0) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i))
    (hΔ : neutralGaussSum S (R 1) (hR 1) false = D) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (t : Fin n → G) (d : Component w → G) (ht : wordRow d w (slotRow w t) = slotRow w t) :
    xSurgeryValue k S D N R hR w t d ht = D ^ (-(Fintype.card (Component w) : ℤ) - 1) *
      ∑ l : ∀ c, Fin (N (d c)), (∏ c, scalarDim k (R (d c) (l c))) *
        colouredBraidTrace S w t d (fun c => R (d c) (l c)) (fun c => hR (d c) (l c)) ht := by
  unfold xSurgeryValue
  rw [hΔ, ← zpow_add₀ hD0]
  ring_nf

/-- The surgery invariant of the 3-sphere, with any map, can only be `D⁻¹`. -/
theorem eq_inv_of_isXSurgeryInvariant_sphere (hS : S.IsGModular) (hD : IsNeutralRank S D)
    (g : C(sphereThree, X)) {z : k}
    (h : IsXSurgeryInvariant k S D φ (Manifold.sphereOrientation 3) g z) : z = D⁻¹ := by
  have := S.grading.monoidalPreadditive
  have := hS.1.linear
  choose N R hR using hS.1.exists_simples
  have hc : ConnectedSpace sphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  refine ((h D⁻¹).1 ⟨N, R, hR, 0, [], _, _, isXBraidSurgery_empty φ g, hS, hD, hc, ?_⟩).symm
  rw [xSurgeryValue_empty, scalarDim_unit k hS.1.unit_end, mul_one]

/-- Without a rank there is no surgery invariant. -/
theorem not_isXSurgeryInvariant_of_not_isNeutralRank (hD : ¬ IsNeutralRank S D) (g : C(sphereThree,
    X))
    (z : k) : ¬ IsXSurgeryInvariant k S D φ (Manifold.sphereOrientation 3) g z := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, -, hD', -⟩ := (h z).2 rfl
  exact hD hD'

/-- Without modularity there is no surgery invariant. -/
theorem not_isXSurgeryInvariant_of_not_isGModular (hS : ¬ S.IsGModular) (g : C(sphereThree, X))
    (z : k) : ¬ IsXSurgeryInvariant k S D φ (Manifold.sphereOrientation 3) g z := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, hS', -⟩ := (h z).2 rfl
  exact hS hS'

end Values

section Trivial

open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold ContDiff

/-- Vector spaces, as a crossed category over the trivial group. -/
noncomputable abbrev vect : BraidedGCrossed ℚ Unit (VecG ℚ (toCocycle (1 : mulAbelianCocycles₃ Unit
    ℚˣ))) :=
  VecG.crossedOfHom 1 (MonoidHom.id Unit)

/-- Vector spaces are modular over the trivial group. -/
theorem isGModular_vect : vect.IsGModular := by
  let : Fintype {g : Unit // (MonoidHom.id Unit) g = 1} := Fintype.ofFinite _
  rw [GRibbonSanity.isGModular_vecG_iff _ _ Function.surjective_id]
  rw [Matrix.det_eq_elem_of_subsingleton _ ⟨1, rfl⟩]
  simp

/-- A representative family of vector spaces has one member, with one basis vector. -/
theorem family_vect (a : Unit) {N : ℕ}
    {R : Fin N → VecG ℚ (toCocycle (1 : mulAbelianCocycles₃ Unit ℚˣ))}
    (h : vect.grading.IsRepresentativeSimples ℚ a R) :
    N = 1 ∧ ∀ i, (∀ p q : (R i).ι, p = q) ∧ scalarDim ℚ (R i) = 1 := by
  obtain ⟨e, he⟩ := VecG.exists_equiv_fibre (MonoidHom.id Unit) a h
  refine ⟨?_, fun i => ?_⟩
  · have : Unique {g : Unit // (MonoidHom.id Unit) g = a} :=
      ⟨⟨⟨a, rfl⟩⟩, fun g => Subsingleton.elim _ _⟩
    simpa using Fintype.card_congr e
  · obtain ⟨⟨p, hp⟩, -⟩ := he i
    have : Unique (R i).ι := ⟨⟨p⟩, hp⟩
    exact ⟨fun q q' => Subsingleton.elim _ _, by simp [VecG.scalarDim_eq]⟩

/-- The rank of vector spaces is a sign. -/
theorem isNeutralRank_vect_iff (D : ℚ) : IsNeutralRank vect D ↔ D ^ 2 = 1 := by
  rw [isNeutralRank_iff_sum_sq isGModular_vect.2.1]
  constructor
  · intro h
    obtain ⟨N, R, hR⟩ := isGModular_vect.1.exists_simples 1
    obtain ⟨rfl, hdim⟩ := family_vect 1 hR
    rw [h 1 R hR, Fin.sum_univ_one, (hdim 0).2, one_pow]
  · intro hD N R hR
    obtain ⟨rfl, hdim⟩ := family_vect 1 hR
    rw [hD, Fin.sum_univ_one, (hdim 0).2, one_pow]

/-- The braiding of a line of vector spaces with itself is the identity. -/
theorem braiding_line (V : VecG ℚ (toCocycle (1 : mulAbelianCocycles₃ Unit ℚˣ)))
    (hV : ∀ p q : V.ι, p = q) : (β_ V V).hom = (1 : ℚ) • 𝟙 (V ⊗ V) := by
  rw [one_smul]
  refine VecG.hom_ext fun p q => ?_
  rw [VecG.mat_braiding_hom, if_pos (Prod.ext (hV _ _) (hV _ _))]
  obtain rfl : p = q := Prod.ext (hV _ _) (hV _ _)
  rw [VecG.mat_id_apply_self]
  rfl

/-- In vector spaces every closed braid coloured by lines has the invariant `1`. -/
theorem colouredBraidTrace_vect {n : ℕ} (w : List (Fin (n - 1) × Bool)) (t : Fin n → Unit)
    (d : Component w → Unit) (V : VecG ℚ (toCocycle (1 : mulAbelianCocycles₃ Unit ℚˣ)))
    (hV : ∀ p q : V.ι, p = q) (hdim : scalarDim ℚ V = 1)
    (hd : ∀ c, vect.grading.component (d c) V) (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace vect w t d (fun _ => V) hd ht = 1 := by
  have hu : Function.Bijective (algebraMap ℚ (End (𝟙_ (VecG ℚ
      (toCocycle (1 : mulAbelianCocycles₃ Unit ℚˣ)))))) := isGModular_vect.1.unit_end
  have hpow : ∀ m, scalarDim ℚ (BraidRep.tensorPow V m) = 1 := fun m => by
    induction m with
    | zero => exact scalarDim_unit ℚ hu
    | succ m ih => exact (scalarDim_tensor ℚ hu _ _).trans (by rw [hdim, ih, one_mul])
  cases n with
  | zero =>
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun l _ => l.1.elim0
    rw [colouredBraidTrace_empty]
    exact hpow 0
  | succ m =>
    refine (colouredBraidTrace_ofBraided (VecG.gradingOfHom (MonoidHom.id Unit)) _ V w t d hd
      ht).trans ?_
    rw [BraidRep.rep_mk_hom_of_braiding_eq_smul (one_ne_zero (α := ℚ)) (braiding_line V hV)]
    simp only [inv_one, ite_self, List.map_const', List.prod_replicate, one_pow, one_smul]
    exact hpow _

/-- In vector spaces every closed braid of `m` components and signature `σ` has the value
`D ^ (-σ - m - 1)`. -/
theorem xSurgeryValue_vect (D : ℚ) {N : Unit → ℕ}
    {R : ∀ a, Fin (N a) → VecG ℚ (toCocycle (1 : mulAbelianCocycles₃ Unit ℚˣ))}
    (hR : ∀ a, vect.grading.IsRepresentativeSimples ℚ a (R a)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → Unit) (d : Component w → Unit)
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    xSurgeryValue ℚ vect D N R (fun a => (hR a).mem) w t d ht =
      D ^ (-ReshetikhinTuraev.braidClosureValue.signature w -
        (Fintype.card (Component w) : ℤ) - 1) := by
  obtain ⟨hN, -⟩ := family_vect () (hR ())
  let i₀ : Fin (N ()) := ⟨0, hN ▸ Nat.one_pos⟩
  have hsub : ∀ i : Fin (N ()), i = i₀ := fun i => Fin.ext (by have := i.isLt; omega)
  obtain ⟨hline, hdim⟩ := (family_vect () (hR ())).2 i₀
  have hΔ : neutralGaussSum vect (R 1) (hR 1).mem false = 1 := by
    have : Unique (Fin (N 1)) := ⟨⟨i₀⟩, hsub⟩
    have hb : (vect.trivialBraiding (R 1 i₀) ((hR 1).mem i₀) (R 1 i₀)).inv = 𝟙 _ := by
      rw [← cancel_epi (vect.trivialBraiding (R 1 i₀) ((hR 1).mem i₀) (R 1 i₀)).hom,
        Iso.hom_inv_id, BraidedGCrossed.trivialBraiding_hom]
      have hu := BraidedGCrossed.ofBraided_unitIso_hom_app (k := ℚ)
        (VecG.gradingOfHom (MonoidHom.id Unit)) (fun g h X hX => by simpa using hX) (R 1 i₀)
      erw [hu]
      change 𝟙 _ = ((β_ (R 1 i₀) (R 1 i₀)).hom ≫ 𝟙 _ ▷ _) ≫ 𝟙 _
      rw [braiding_line _ hline]
      simp
    refine (Fintype.sum_unique _).trans ?_
    rw [hsub default, cond_false]
    change scalarDim ℚ (R 1 i₀) * scalarTrace ℚ
      (vect.trivialBraiding (R 1 i₀) ((hR 1).mem i₀) (R 1 i₀)).inv = 1
    rw [hb, hdim, one_mul]
    exact (scalarDim_tensor ℚ isGModular_vect.1.unit_end _ _).trans (by rw [hdim, one_mul])
  have : Unique (∀ c : Component w, Fin (N (d c))) :=
    ⟨⟨fun _ => i₀⟩, fun l => funext fun c => hsub (l c)⟩
  unfold xSurgeryValue
  rw [hΔ, one_zpow, one_mul, Fintype.sum_unique]
  refine (congrArg (_ * ·) (?_ : _ = (1 : ℚ))).trans (mul_one _)
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun c _ => ?_) ?_).trans (one_mul 1)
  · exact (congrArg (fun i => scalarDim ℚ (R () i)) (hsub _)).trans hdim
  have hl : (fun c => R (d c) ((default : ∀ c : Component w, Fin (N (d c))) c)) =
      fun _ => R () i₀ := funext fun c => congrArg (R ()) (hsub _)
  have key : ∀ (V : Component w → _) (hV : ∀ c, vect.grading.component (d c) (V c)),
      V = (fun _ => R () i₀) → colouredBraidTrace vect w t d V hV ht = 1 := by
    rintro V hV rfl
    exact colouredBraidTrace_vect w t d (R () i₀) hline hdim _ _
  exact key _ _ hl

variable {X : Type} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* Unit)

/-- In vector spaces a rank `D` is the surgery invariant of the 3-sphere, if it is the value of all
closed braids that present the 3-sphere. -/
theorem isXSurgeryInvariant_sphere_vect_of_forall {D : ℚ} (hD : D ^ 2 = 1) (g : C(sphereThree, X))
    (h : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → Unit) (d : Component w → Unit),
      IsXBraidSurgery φ w t d (Manifold.sphereOrientation 3) g →
        D ^ (-ReshetikhinTuraev.braidClosureValue.signature w -
          (Fintype.card (Component w) : ℤ) - 1) = D) :
    IsXSurgeryInvariant ℚ vect D φ (Manifold.sphereOrientation 3) g D := by
  intro z'
  constructor
  · rintro ⟨N, R, hR, n, w, t, d, hw, -, -, -, rfl⟩
    rw [xSurgeryValue_vect D hR, h n w t d hw]
  · rintro rfl
    choose N R hR using isGModular_vect.1.exists_simples
    have hc : ConnectedSpace sphereThree := Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
    refine ⟨N, R, hR, 0, [], _, _, isXBraidSurgery_empty φ g, isGModular_vect,
      (isNeutralRank_vect_iff _).2 hD, hc, ?_⟩
    rw [xSurgeryValue_vect _ hR, h _ _ _ _ (isXBraidSurgery_empty φ g)]

/-- **Example.**  In the modular category of vector spaces with `D = 1` the 3-sphere has the
surgery invariant `1`, whatever the map. -/
theorem isXSurgeryInvariant_sphere_vect (g : C(sphereThree, X)) :
    IsXSurgeryInvariant ℚ vect 1 φ (Manifold.sphereOrientation 3) g 1 :=
  isXSurgeryInvariant_sphere_vect_of_forall φ (one_pow 2) g fun _ _ _ _ _ => one_zpow _

/-- **The choice of the square root.**  With `D = -1` the 3-sphere has the surgery invariant `-1`,
whatever the map. -/
theorem isXSurgeryInvariant_sphere_vect_neg (g : C(sphereThree, X)) :
    IsXSurgeryInvariant ℚ vect (-1) φ (Manifold.sphereOrientation 3) g (-1) := by
  refine isXSurgeryInvariant_sphere_vect_of_forall φ (by norm_num) g fun n w t d h => ?_
  have hcard := (ShortProofs.SurgeryTernary.det_eq_neg_one_pow_negInertia
    (ReshetikhinTuraev.linkingMatrix_isSymm w)
    (ShortProofs.SurgeryTernary.isUnit_det_of_isXBraidSurgery h)).2
  refine Odd.neg_one_zpow ?_
  unfold ReshetikhinTuraev.braidClosureValue.signature Matrix.signature
  rw [← hcard]
  exact ⟨-(((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia : ℤ) - 1, by
    push_cast
    ring⟩

/-- The value `2` is not the surgery invariant of the 3-sphere in vector spaces. -/
theorem not_isXSurgeryInvariant_sphere_vect_two (g : C(sphereThree, X)) :
    ¬ IsXSurgeryInvariant ℚ vect 1 φ (Manifold.sphereOrientation 3) g 2 := fun h => by
  have := (h 1).1 (((isXSurgeryInvariant_sphere_vect φ g) 1).2 rfl)
  norm_num at this

end Trivial

section Lines

variable {k : Type w} [Field k] {A : Type u} [CommGroup A] {G : Type w'} [Group G]

/-- A representative family of the simple lines contains a line with every label. -/
theorem exists_as_eq_of_isRepresentativeSimples {N : ℕ} {I : Fin N → PointedSkel k A}
    (hI : (PointedSkel.crossedUntwisted k A G).grading.IsRepresentativeSimples k 1 I) :
    Function.Surjective fun i => (I i).as := fun a => by
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := hI.exists_decomposition ⟨a⟩ rfl
  obtain ⟨l, hl⟩ := PointedSkel.exists_as_eq_of_isBilimit b hb
  exact ⟨s l, hl.trans (PointedSkel.as_eq_of_iso e).symm⟩

/-- **The left and the right dimension.**  Lines labelled by a finite group and graded by the
trivial group have as rank a square root of their number, whatever the pivotal character: the left
dimension `χ(a)⁻¹` of a line is cancelled by the right dimension `χ(a)`. -/
theorem isNeutralRank_lines_iff [Finite A] [Subsingleton G] (χ : A →* kˣ) (D : k) :
    letI := PointedSkel.charPivotal χ
    IsNeutralRank (PointedSkel.crossedUntwisted k A G) D ↔ D ^ 2 = Nat.card A := by
  let := PointedSkel.charPivotal χ
  have hend : ∀ r : k, endScalar k (r • 𝟙 (𝟙_ (PointedSkel k A))) = r := fun r =>
    endScalar_smul_id k (PointedSkel.id_ne_zero _) r
  have hterm : ∀ X : PointedSkel k A,
      scalarDim k X * endScalar k (rightTrace (𝟙 X)) = 1 := fun X => by
    have h1 : dim X = (((χ X.as)⁻¹ : kˣ) : k) • 𝟙 (𝟙_ (PointedSkel k A)) := PointedSkel.hom_ext (by
      change (leftTrace (𝟙 X)).1 = _
      rw [PointedSkel.leftTrace_val]
      simp [PointedSkel.charPivotal_inv_val])
    have h2 : rightTrace (𝟙 X) = (χ X.as : k) • 𝟙 (𝟙_ (PointedSkel k A)) := PointedSkel.hom_ext (by
      rw [PointedSkel.rightTrace_val]
      simp [PointedSkel.charPivotal_hom_val])
    rw [scalarDim, h1, h2, hend, hend, Units.inv_mul]
  have hcard : ∀ (N : ℕ) (I : Fin N → PointedSkel k A),
      (PointedSkel.crossedUntwisted k A G).grading.IsRepresentativeSimples k 1 I →
        N = Nat.card A := fun N I hI => by
    refine (Nat.card_fin N).symm.trans
      (Nat.card_congr (Equiv.ofBijective (fun i => (I i).as) ⟨?_, ?_⟩))
    · intro i j e
      by_contra hne
      exact one_ne_zero (α := k) (congrArg Subtype.val
        (hI.eq_zero i j hne (PointedSkel.ofScalar e 1)))
    · exact exists_as_eq_of_isRepresentativeSimples hI
  obtain ⟨e⟩ : Nonempty (Fin (Nat.card A) ≃ A) := ⟨(Finite.equivFin A).symm⟩
  have hI : (PointedSkel.crossedUntwisted k A G).grading.IsRepresentativeSimples k 1
      fun i => (⟨e i⟩ : PointedSkel k A) := by
    refine (TensorCat.Grading.isRepresentativeSet_of_components (n := fun _ : G => Nat.card A)
      (I := fun _ i => (⟨e i⟩ : PointedSkel k A)) (fun _ => Nat.card_pos) ⟨e.symm 1, ?_⟩
      (fun g i => Subsingleton.elim 1 g ▸ rfl) (fun _ i => ⟨?_, fun f => ?_⟩)
      (fun _ i j hij f => PointedSkel.hom_ext (PointedSkel.val_eq_zero f
        fun h => hij (e.injective h))) fun _ X _ => ?_).isRepresentativeSimples 1
    · exact congrArg (fun a => (⟨a⟩ : PointedSkel k A)) (e.apply_symm_apply 1)
    · intro r r' h
      have h' := congrArg Subtype.val h
      simp only [Algebra.algebraMap_eq_smul_one] at h'
      exact (mul_one r).symm.trans (h'.trans (mul_one r'))
    · refine ⟨f.1, PointedSkel.hom_ext ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact mul_one _
    · refine ⟨1, fun _ => e.symm X.as, _, ⟨Limits.biproduct.isBilimit _⟩, ?_⟩
      exact ⟨PointedSkel.scalarIso (e.apply_symm_apply X.as).symm 1 ≪≫
        (Limits.biproductUniqueIso fun _ : Fin 1 =>
          (⟨e (e.symm X.as)⟩ : PointedSkel k A)).symm⟩
  unfold IsNeutralRank
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  exact ⟨fun h => h _ _ hI, fun h N I hI' => by rw [hcard N I hI', h]⟩

/-- **No family, no condition.**  Lines labelled by an infinite group have no finite representative
family, so that every scalar is a rank. -/
theorem isNeutralRank_lines_of_infinite [Infinite A] [Subsingleton G] (χ : A →* kˣ) (D : k) :
    letI := PointedSkel.charPivotal χ
    IsNeutralRank (PointedSkel.crossedUntwisted k A G) D := fun _ _ hI =>
  have := Finite.of_surjective _ (exists_as_eq_of_isRepresentativeSimples hI)
  (not_finite A).elim

end Lines

section ColouredBraid

open FurtherTheory.GraphHQFT (GraphDiagram strandRow wordDiagram)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A closed braid on `n` strands with labels in its slots and colours on its components. -/
structure ColouredBraid (S : BraidedGCrossed k G C) (n : ℕ) where
  /-- The word of the braid. -/
  word : List (Fin (n - 1) × Bool)
  /-- The group elements that move the colours in the slots. -/
  label : Fin n → G
  /-- The degrees of the components. -/
  degree : Component word → G
  /-- The colours of the components. -/
  colour : Component word → C
  /-- Each colour has the degree of its component. -/
  mem : ∀ c, S.grading.component (degree c) (colour c)
  /-- The labels return to themselves along the braid. -/
  returns : Returns word label degree

/-- The trace of a conjugate. -/
theorem scalarTrace_conj [RightRigidCategory C] [PivotalCategoryB C] {X Y : C} (e : X ≅ Y)
    (f : Y ⟶ Y) : scalarTrace k (e.hom ≫ f ≫ e.inv) = scalarTrace k f := by
  rw [scalarTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {S : BraidedGCrossed k G C} {n : ℕ}

/-- The self-braidings of isomorphic objects of degree `1` have the same traces. -/
theorem scalarTrace_trivialBraiding_of_iso [RightRigidCategory C] [PivotalCategoryB C]
    (positive : Bool) {X Y : C} (hX : S.grading.component 1 X) (hY : S.grading.component 1 Y)
    (e : X ≅ Y) :
    scalarTrace k (bif positive then (S.trivialBraiding X hX X).hom
        else (S.trivialBraiding X hX X).inv) =
      scalarTrace k (bif positive then (S.trivialBraiding Y hY Y).hom
        else (S.trivialBraiding Y hY Y).inv) := by
  rw [FurtherTheory.trivialBraiding_eq_conj hX hY e]
  cases positive
  · exact (congrArg (scalarTrace k) (Category.assoc _ _ _)).trans (scalarTrace_conj (e ⊗ᵢ e) _)
  · exact scalarTrace_conj (e ⊗ᵢ e) _

namespace ColouredBraid

/-- The label, the degree and the colour in each slot, from left to right. -/
def strands (b : ColouredBraid S n) : List (G × G × C) :=
  List.ofFn fun a => (b.label a, b.degree (Component.mk _ a), b.colour (Component.mk _ a))

variable [RightRigidCategory C]

/-- The closed braid as a diagram of a coloured `G`-graph. -/
def diagram (b : ColouredBraid S n) :
    GraphDiagram S FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  ((wordDiagram b.mem b.word (slotRow b.word b.label)).comp
    (.strands (eqToHom (congrArg (strandRow b.mem) b.returns)))).closure

variable [PivotalCategoryB C]

/-- The invariant of the closed braid. -/
noncomputable def value (b : ColouredBraid S n) : k :=
  colouredBraidTrace S b.word b.label b.degree b.colour b.mem b.returns

/-- **The functor of coloured `G`-graphs.**  The invariant is the scalar that the functor `F` gives
to the diagram. -/
theorem value_eq_endScalar_eval (b : ColouredBraid S n) :
    b.value = endScalar k b.diagram.eval :=
  (Supplements.endScalar_closedStrands b.mem _ _ b.returns).symm

/-- **Invariance under isotopy.**  In a `G`-ribbon category closed braids with isotopic diagrams
have the same invariant. -/
theorem value_eq_of_isotopic (hS : S.IsGRibbon) {m : ℕ} {b : ColouredBraid S n}
    {b' : ColouredBraid S m} (h : b.diagram.Isotopic b'.diagram) : b.value = b'.value :=
  Supplements.colouredBraidTrace_eq_of_isotopic hS b.mem b.returns b'.mem b'.returns h

/-- **The braid relations.**  Two words of one braid have the same invariant. -/
theorem value_eq_of_mk_eq {b b' : ColouredBraid S n}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk b.word) =
      Braid.BraidGroup.mk n (FreeGroup.mk b'.word)) (hs : b.strands = b'.strands) :
    b.value = b'.value := by
  obtain ⟨w, t, d, V, hV, ht⟩ := b
  obtain ⟨w', t', d', V', hV', ht'⟩ := b'
  have key := fun a => congrFun (List.ofFn_injective hs) a
  obtain rfl : t = t' := funext fun a => (Prod.mk.inj (key a)).1
  exact Supplements.colouredBraidTrace_eq_of_mk_eq S h t hV hV'
    (fun a => (Prod.mk.inj (Prod.mk.inj (key a)).2).1)
    (fun a => (Prod.mk.inj (Prod.mk.inj (key a)).2).2) ht ht'

/-- **Conjugation.**  The closures of `u v` and of `v u` have the same invariant, if the strands of
the second are those between the two words of the first. -/
theorem value_eq_of_append_comm {b b' : ColouredBraid S n} {u v : List (Fin (n - 1) × Bool)}
    (hb : b.word = u ++ v) (hb' : b'.word = v ++ u)
    (hs : b'.strands = (wordRow b.degree v (slotRow b.word b.label)).map fun s =>
      (s.1, b.degree s.2, b.colour s.2)) : b.value = b'.value := by
  obtain ⟨w, t, d, V, hV, ht⟩ := b
  obtain ⟨w', t', d', V', hV', ht'⟩ := b'
  obtain rfl : w = u ++ v := hb
  obtain rfl : w' = v ++ u := hb'
  obtain ⟨t₁, ht₁, h₁, h₂⟩ := Supplements.colouredBraidTrace_append_comm S u v t d V hV ht
  have key : ∀ b : Fin n, t₁ b = t' b ∧
      d' (Component.mk _ b) = d (Supplements.turn u v (Component.mk _ b)) ∧
      V' (Component.mk _ b) = V (Supplements.turn u v (Component.mk _ b)) := fun b => by
    have e₁ := congrArg (·[b.val]?) h₁
    have e₂ := congrArg (·[b.val]?) hs
    have e₃ := Supplements.snd_wordRow d v (slotRow (u ++ v) t) List.length_ofFn b
    simp only [strands, slotRow, List.getElem?_map, List.getElem?_ofFn, Fin.is_lt, dite_true,
      Option.map_some] at e₁ e₂ e₃
    obtain ⟨s, hs, hs'⟩ := Option.map_eq_some_iff.1 e₁.symm
    rw [hs, Option.map_some, Option.some_inj] at e₂ e₃
    rw [Prod.mk.injEq, Prod.mk.injEq, e₃] at e₂
    exact ⟨hs'.symm.trans e₂.1.symm, e₂.2⟩
  obtain rfl : t₁ = t' := funext fun b => (key b).1
  obtain rfl : d' = d ∘ Supplements.turn u v := funext fun c => by
    obtain ⟨b, rfl⟩ := Component.mk_surjective _ c
    exact (key b).2.1
  obtain rfl : V' = V ∘ Supplements.turn u v := funext fun c => by
    obtain ⟨b, rfl⟩ := Component.mk_surjective _ c
    exact (key b).2.2
  exact h₂

/-- The word `w` on the last strands, then a crossing of the first two strands: its closure is that
of `w` with a curl in the first strand. -/
def curled (positive : Bool) (w : List (Fin (n + 1 - 1) × Bool)) :
    List (Fin (n + 1 + 1 - 1) × Bool) :=
  (⟨0, Nat.succ_pos n⟩, positive) :: w.map fun l => (l.1.succ, l.2)

/-- **The framing.**  A curl in a strand of degree `1` with a simple colour `X` multiplies the
invariant by the twist of `X` or its inverse, which is the trace of the self-braiding over the
dimension. -/
theorem scalarDim_mul_value_curled (hS : S.IsGModular) (positive : Bool)
    {b : ColouredBraid S (n + 1)} {b' : ColouredBraid S (n + 1 + 1)}
    (hw : b'.word = curled positive b.word) {X : C} (hX : S.grading.component 1 X)
    (hend : Function.Bijective (algebraMap k (End X))) (hb : b.strands.head? = some (1, 1, X))
    (hs : b'.strands = (1, 1, X) :: b.strands) :
    scalarDim k X * b'.value = scalarTrace k (bif positive then (S.trivialBraiding X hX X).hom
      else (S.trivialBraiding X hX X).inv) * b.value := by
  have := S.grading.monoidalPreadditive
  have := hS.1.linear
  obtain ⟨w, t, d, V, hV, ht⟩ := b
  obtain ⟨w', t', d', V', hV', ht'⟩ := b'
  obtain rfl : w' = curled positive w := hw
  simp only [strands, List.ofFn_succ, List.head?_cons, Option.some_inj, Prod.mk.injEq] at hb
  have hs' := List.cons.inj (List.ofFn_succ.symm.trans hs)
  have key := fun a => congrFun (List.ofFn_injective hs'.2) a
  have h0 : Component.mk (Supplements.stabilise positive w) 0 = Component.mk _ (Fin.succ 0) :=
    (Component.mk_eq_mk_iff _ _ _).2
      (Equiv.Perm.SameCycle.symm ⟨1, Supplements.strandPerm_stabilise_one positive w⟩)
  obtain rfl : t' = Fin.cons (t 0) t := funext fun a => by
    induction a using Fin.cases with
    | zero => exact (Prod.mk.inj hs'.1).1.trans hb.1.symm
    | succ a => exact (Prod.mk.inj (key a)).1
  obtain rfl : d' = d ∘ Supplements.collapse positive w := funext fun c => by
    obtain ⟨b, rfl⟩ := Component.mk_surjective _ c
    induction b using Fin.cases with
    | zero => exact (congrArg d' h0).trans (Prod.mk.inj (Prod.mk.inj (key 0)).2).1
    | succ b => exact (Prod.mk.inj (Prod.mk.inj (key b)).2).1
  obtain rfl : V' = V ∘ Supplements.collapse positive w := funext fun c => by
    obtain ⟨b, rfl⟩ := Component.mk_surjective _ c
    induction b using Fin.cases with
    | zero => exact (congrArg V' h0).trans (Prod.mk.inj (Prod.mk.inj (key 0)).2).2
    | succ b => exact (Prod.mk.inj (Prod.mk.inj (key b)).2).2
  have e : (S.action.F (t 0)).obj (V (Component.mk w 0)) ≅ X := by
    rw [hb.1, hb.2.2]
    exact S.action.unitIso.app X
  have hX' : S.grading.component 1 ((S.action.F (t 0)).obj (V (Component.mk w 0))) := by
    simpa [hb.1, hb.2.2] using S.map_component 1 1 _ hX
  have := Supplements.scalarDim_mul_colouredBraidTrace_stabilise S hS.1.unit_end positive w t d V
    hV ht hb.2.1 rfl hX' fun f => by
      obtain ⟨q, hq⟩ := hend.2 (e.inv ≫ f ≫ e.hom)
      refine ⟨q, ?_⟩
      rw [algebraMap_end_apply] at hq ⊢
      rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, Category.assoc, ← hq]
      simp
  rwa [scalarDim_eq_of_iso k e, scalarTrace_trivialBraiding_of_iso positive hX' hX e] at this

/-- **The framed Markov moves.**  Two curls of opposite signs in the first strand, of any degree and
colour, do not change the invariant. -/
theorem value_curled_curled (hS : S.IsGRibbon) (positive : Bool) {b : ColouredBraid S (n + 1)}
    {b' : ColouredBraid S (n + 1 + 1 + 1)}
    (hw : b'.word = curled (!positive) (curled positive b.word))
    (hs : b'.strands.drop 2 = b.strands) : b'.value = b.value := by
  obtain ⟨w, t, d, V, hV, ht⟩ := b
  obtain ⟨w', t', d', V', hV', ht'⟩ := b'
  obtain rfl : w' = curled (!positive) (curled positive w) := hw
  have h := fun a => congrFun (List.ofFn_injective ((congrArg (List.drop 2)
    (List.ofFn_succ.trans (congrArg _ List.ofFn_succ))).symm.trans hs)) a
  let W := Supplements.stabilise positive w
  have h0 : Component.mk (Supplements.stabilise (!positive) W) 0 = Component.mk _ (Fin.succ 0) :=
    (Component.mk_eq_mk_iff _ _ _).2
      (Equiv.Perm.SameCycle.symm ⟨1, Supplements.strandPerm_stabilise_one (!positive) W⟩)
  have h1 : Component.mk (Supplements.stabilise (!positive) W) (Fin.succ 0) =
      Component.mk _ (Fin.succ (Fin.succ 0)) :=
    (Component.mk_eq_mk_iff _ _ _).2 (Equiv.Perm.SameCycle.symm ⟨1,
      (Supplements.strandPerm_stabilise_succ (!positive) W (Fin.succ_ne_zero 0)).trans
        (congrArg Fin.succ (Supplements.strandPerm_stabilise_one positive w))⟩)
  obtain rfl : d' = d ∘ Supplements.collapseTwice positive w := funext fun c => by
    obtain ⟨b, rfl⟩ := Component.mk_surjective _ c
    induction b using Fin.cases with
    | zero => exact (congrArg d' (h0.trans h1)).trans (Prod.mk.inj (Prod.mk.inj (h 0)).2).1
    | succ b =>
      induction b using Fin.cases with
      | zero => exact (congrArg d' h1).trans (Prod.mk.inj (Prod.mk.inj (h 0)).2).1
      | succ b => exact (Prod.mk.inj (Prod.mk.inj (h b)).2).1
  obtain rfl : V' = V ∘ Supplements.collapseTwice positive w := funext fun c => by
    obtain ⟨b, rfl⟩ := Component.mk_surjective _ c
    induction b using Fin.cases with
    | zero => exact (congrArg V' (h0.trans h1)).trans (Prod.mk.inj (Prod.mk.inj (h 0)).2).2
    | succ b =>
      induction b using Fin.cases with
      | zero => exact (congrArg V' h1).trans (Prod.mk.inj (Prod.mk.inj (h 0)).2).2
      | succ b => exact (Prod.mk.inj (Prod.mk.inj (h b)).2).2
  obtain rfl : t' = Supplements.slotsTwice positive w d t := by
    have e₁ : (slotRow (Supplements.stabilise (!positive) W) t').map
        (Prod.map id (Supplements.collapseTwice positive w)) =
          (t' 0, Component.mk w 0) :: (t' 1, Component.mk w 0) :: slotRow w t := by
      refine List.map_ofFn.trans (List.ofFn_succ.trans (congrArg _ (List.ofFn_succ.trans
        (congrArg _ (congrArg List.ofFn (funext fun a => ?_))))))
      exact Prod.ext (Prod.mk.inj (h a)).1 rfl
    have e₂ := (Supplements.wordRow_map d (Supplements.collapseTwice positive w) _ _).symm.trans
      (congrArg (List.map (Prod.map id (Supplements.collapseTwice positive w))) ht')
    have e₃ : slotRow w t = (t 0, Component.mk w 0) ::
      List.ofFn fun a : Fin n => (t a.succ, Component.mk w a.succ) := List.ofFn_succ
    have e₄ := (Supplements.wordRow_stabilise_cons d (!positive) W _
      (Supplements.wordRow_stabilise_cons d positive w _ ht)).symm.trans
        ((congrArg (wordRow d _) e₁.symm).trans (e₂.trans e₁))
    rw [e₃] at e₄
    have e₅ : t' 0 = (Supplements.selfUnder d (t 0, Component.mk w 0)).1 ∧
        t' 1 = bif positive then t 0
          else (Supplements.selfUnder d (t 0, Component.mk w 0)).1 := by
      cases positive <;>
        simp only [crossRow, Supplements.selfUnder, Bool.not_true, Bool.not_false, cond_true,
          cond_false, List.cons.injEq, Prod.mk.injEq, and_true] at e₄ ⊢
      · have e₆ := inv_mul_eq_iff_eq_mul.1 e₄.2.2
        exact ⟨e₄.2.1.trans e₆, e₆⟩
      · exact ⟨e₄.2.2 ▸ e₄.1.symm, e₄.2.2⟩
    funext a
    induction a using Fin.cases with
    | zero => exact e₅.1
    | succ a =>
      induction a using Fin.cases with
      | zero => exact e₅.2
      | succ a => exact (Prod.mk.inj (h a)).1
  exact Supplements.colouredBraidTrace_stabilise_twice S hS positive w t d V hV ht

end ColouredBraid

end ColouredBraid

section Neutral

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The crossed braiding of an object of degree `1` is that of the neutral component. -/
theorem braiding_eq_trivialBraiding {g : G} (hg : g = 1) {A : C} (hA : S.grading.component g A)
    (hA' : S.grading.component 1 A) (b : G) (X : C) :
    ((S.braiding g A hA ((S.action.F b).obj X)).hom ≫ (S.action.γ g b).hom.app X ▷ A) ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj X) (by rw [hg, one_mul])) ▷ A =
      (S.trivialBraiding A hA' ((S.action.F b).obj X)).hom := by
  subst hg
  rw [BraidedGCrossed.trivialBraiding_hom, S.action.unitIso_hom_app_F, comp_whiskerRight,
    Category.assoc]

/-- The same for the inverse braiding. -/
theorem braiding_inv_eq_trivialBraiding {g a b : G} (hg : g = 1) (hb : b = a) (h : a = g * b)
    {A : C} (hA : S.grading.component g A) (hA' : S.grading.component 1 A) (X : C) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj X) h) ≫ (S.action.γ g b).inv.app X) ▷ A ≫
        (S.braiding g A hA ((S.action.F b).obj X)).inv) ≫
          A ◁ eqToHom (congrArg (fun m => (S.action.F m).obj X) hb) =
      (S.trivialBraiding A hA' ((S.action.F a).obj X)).inv := by
  subst hg hb
  rw [← cancel_epi (S.trivialBraiding A hA' ((S.action.F b).obj X)).hom, Iso.hom_inv_id,
    BraidedGCrossed.trivialBraiding_hom, S.action.unitIso_hom_app_F]
  simp [← comp_whiskerRight_assoc]

/-- The braidings of isomorphic objects of degree `1` are conjugate. -/
theorem trivialBraiding_conj {A A' B B' : C} (hA : S.grading.component 1 A)
    (hA' : S.grading.component 1 A') (e : A ≅ A') (f : B ≅ B') :
    (S.trivialBraiding A hA B).hom =
      (e.hom ⊗ₘ f.hom) ≫ (S.trivialBraiding A' hA' B').hom ≫ (f.inv ⊗ₘ e.inv) := by
  have h₁ := S.trivialBraiding_naturality_left hA hA' e.hom B
  have h₂ := S.trivialBraiding_naturality_right A' hA' f.hom
  rw [MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% h₂, reassoc_of% h₁]
  simp [MonoidalCategory.tensorHom_def]

variable {ι : Type} (d : ι → G) (V : ι → C) (hV : ∀ c, S.grading.component (d c) (V c))

/-- Where the strand that passes over has the degree `1`, a crossing is the braiding of the
neutral component or its inverse. -/
theorem crossHom_of_degree_eq_one (positive : Bool) (a b : G × ι) (r : List (G × ι))
    (h : strandDegree d (bif positive then a else b) = 1)
    (hA : S.grading.component 1 ((S.action.F a.1).obj (V a.2)))
    (hB : S.grading.component 1 ((S.action.F b.1).obj (V b.2)))
    (e : crossRow d 0 positive (a :: b :: r) = b :: a :: r) :
    crossHom S d V hV 0 positive (a :: b :: r) ≫ eqToHom (congrArg (rowObj S V) e) =
      (α_ _ _ _).inv ≫ (bif positive then S.trivialBraiding _ hA ((S.action.F b.1).obj (V b.2))
        else (S.trivialBraiding _ hB ((S.action.F a.1).obj (V a.2))).symm).hom ▷ rowObj S V r ≫
        (α_ _ _ _).hom := by
  cases positive
  · have key : ∀ {Y Y' A R Z : C} (f : Z ⟶ (A ⊗ Y) ⊗ R) (h : Y = Y'),
        (f ≫ (α_ A Y R).hom) ≫ eqToHom (congrArg (fun Y => A ⊗ (Y ⊗ R)) h) =
          f ≫ (A ◁ eqToHom h) ▷ R ≫ (α_ A Y' R).hom := by
      rintro Y _ A R Z f rfl
      simp
    have h : strandDegree d b = 1 := h
    rw [cond_false, Iso.symm_hom, ← braiding_inv_eq_trivialBraiding S h
        (b := (strandDegree d b)⁻¹ * a.1) (by simp [h]) (mul_inv_cancel_left _ _).symm
        (S.map_component b.1 (d b.2) _ (hV b.2)) hB (V a.2),
      comp_whiskerRight _ (_ ◁ eqToHom _), Category.assoc, ← Category.assoc (α_ _ _ _).inv]
    exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (key _ _)
  · have key : ∀ {Y Y' A R Z : C} (f : Z ⟶ (Y ⊗ A) ⊗ R) (h : Y = Y'),
        (f ≫ (α_ Y A R).hom) ≫ eqToHom (congrArg (· ⊗ (A ⊗ R)) h) =
          f ≫ (eqToHom h ▷ A) ▷ R ≫ (α_ Y' A R).hom := by
      rintro Y _ A R Z f rfl
      simp
    rw [cond_true, ← braiding_eq_trivialBraiding S h (S.map_component a.1 (d a.2) _ (hV a.2)) hA
      b.1 (V b.2), comp_whiskerRight _ (eqToHom _ ▷ _), Category.assoc,
      ← Category.assoc (α_ _ _ _).inv]
    exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (key _ _)

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The framing.**  One crossing of a strand of degree `1` with itself has the trace of the
self-braiding or of its inverse. -/
theorem scalarTrace_wordHom_kink (positive : Bool) (a b : G × ι)
    (h : wordRow d ([(0, positive)] : List (Fin (2 - 1) × Bool)) [a, b] = [a, b])
    (hA : S.grading.component 1 ((S.action.F a.1).obj (V a.2))) :
    scalarTrace k (wordHom S d V hV ([(0, positive)] : List (Fin (2 - 1) × Bool)) [a, b] ≫
        eqToHom (congrArg (rowObj S V) h)) =
      scalarTrace k (bif positive then S.trivialBraiding _ hA ((S.action.F a.1).obj (V a.2))
        else (S.trivialBraiding _ hA ((S.action.F a.1).obj (V a.2))).symm).hom := by
  obtain rfl : b = a := by
    cases positive
    · exact (List.cons.inj h).1
    · exact (List.cons.inj (List.cons.inj h).2).1.symm
  have hb : strandDegree d b = 1 := by
    cases positive <;> simpa [wordRow, crossRow] using congrArg (fun r => (r.map Prod.fst).prod) h
  refine (congrArg (scalarTrace k) ((congrArg (· ≫ _) (Category.id_comp _)).trans
    (crossHom_of_degree_eq_one S d V hV positive b b [] (by cases positive <;> exact hb)
      hA hA h))).trans ?_
  rw [← scalarTrace_conj (k := k) ((α_ _ _ (𝟙_ C)).symm ≪≫ ρ_ _)]
  refine congrArg (scalarTrace k) ?_
  simp [rowObj]

omit [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The labels of a Hopf link return to themselves exactly when both strands have the degree `1`. -/
theorem wordRow_hopf_iff (a b : G × ι) :
    wordRow d ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) [a, b] = [a, b] ↔
      strandDegree d a = 1 ∧ strandDegree d b = 1 := by
  constructor
  · intro h
    have ha : strandDegree d a = 1 := by
      simpa [wordRow, crossRow] using congrArg (fun r => (r.getD 1 a).1) h
    refine ⟨ha, ?_⟩
    simpa [wordRow, crossRow, ha] using congrArg (fun r => (r.getD 0 a).1) h
  · rintro ⟨ha, hb⟩
    simp [wordRow, crossRow, ha, hb]

/-- Two positive crossings of two strands have the trace of the double braiding in the neutral
component. -/
theorem scalarTrace_wordHom_hopf (a b : G × ι)
    (h : wordRow d ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) [a, b] = [a, b])
    (hA : S.grading.component 1 ((S.action.F a.1).obj (V a.2)))
    (hB : S.grading.component 1 ((S.action.F b.1).obj (V b.2))) :
    scalarTrace k (wordHom S d V hV ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) [a, b] ≫
        eqToHom (congrArg (rowObj S V) h)) =
      scalarTrace k ((S.trivialBraiding _ hA ((S.action.F b.1).obj (V b.2))).hom ≫
        (S.trivialBraiding _ hB ((S.action.F a.1).obj (V a.2))).hom) := by
  obtain ⟨ha, hb⟩ := (wordRow_hopf_iff d a b).1 h
  have e₁ : crossRow d 0 true [a, b] = [b, a] := by simp [crossRow, ha]
  have e₂ : crossRow d 0 true [b, a] = [a, b] := by simp [crossRow, hb]
  have key : ∀ {r₁ r₂ : List (G × ι)} (e : r₁ = r₂) (h₁ : crossRow d 0 true r₁ = [a, b])
      (h₂ : crossRow d 0 true r₂ = [a, b]),
      crossHom S d V hV 0 true r₁ ≫ eqToHom (congrArg (rowObj S V) h₁) =
        eqToHom (congrArg (rowObj S V) e) ≫ crossHom S d V hV 0 true r₂ ≫
          eqToHom (congrArg (rowObj S V) h₂) := by
    rintro _ _ rfl _ _
    simp
  have h₁ : wordHom S d V hV ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) [a, b] ≫
      eqToHom (congrArg (rowObj S V) h) =
        (crossHom S d V hV 0 true [a, b] ≫ eqToHom (congrArg (rowObj S V) e₁)) ≫
          crossHom S d V hV 0 true [b, a] ≫ eqToHom (congrArg (rowObj S V) e₂) := by
    rw [Category.assoc, ← key e₁ h e₂, ← Category.assoc]
    exact congrArg (fun f => (f ≫ _) ≫ _) (Category.id_comp _)
  rw [h₁, crossHom_of_degree_eq_one S d V hV true a b [] ha hA hB e₁,
    crossHom_of_degree_eq_one S d V hV true b a [] hb hB hA e₂,
    ← scalarTrace_conj (k := k) ((α_ _ _ (𝟙_ C)).symm ≪≫ ρ_ _)]
  refine congrArg (scalarTrace k) ?_
  simp [rowObj]

end Neutral

section Hopf

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C)

variable {S}

/-- The double braidings of isomorphic objects of degree `1` have the same traces. -/
theorem scalarTrace_double_braiding_of_iso {A A' B B' : C} (hA : S.grading.component 1 A)
    (hA' : S.grading.component 1 A') (hB : S.grading.component 1 B)
    (hB' : S.grading.component 1 B') (e : A ≅ A') (e' : B ≅ B') :
    scalarTrace k ((S.trivialBraiding A hA B).hom ≫ (S.trivialBraiding B hB A).hom) =
      scalarTrace k ((S.trivialBraiding A' hA' B').hom ≫ (S.trivialBraiding B' hB' A').hom) := by
  rw [trivialBraiding_conj S hA hA' e e', trivialBraiding_conj S hB hB' e' e]
  refine Eq.trans (congrArg (scalarTrace k) ?_) (scalarTrace_conj (e ⊗ᵢ e') _)
  simp

namespace ColouredBraid

/-- **The S-matrix.**  A Hopf link coloured by two objects of degree `1` has the trace of their
double braiding, the entry of the matrix that is invertible for a `G`-modular category. -/
theorem value_hopf {b : ColouredBraid S 2} (hw : b.word = hopfWord) {X Y : C}
    (hX : S.grading.component 1 X) (hY : S.grading.component 1 Y)
    (hs : b.strands = [(1, 1, X), (1, 1, Y)]) :
    b.value = scalarTrace k ((S.trivialBraiding X hX Y).hom ≫ (S.trivialBraiding Y hY X).hom) := by
  obtain ⟨w, t, d, V, hV, ht⟩ := b
  obtain rfl : w = hopfWord := hw
  have hs' : [(t 0, d (Component.mk _ 0), V (Component.mk _ 0)),
      (t 1, d (Component.mk _ 1), V (Component.mk _ 1))] = [(1, 1, X), (1, 1, Y)] := hs
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hs'
  obtain ⟨⟨h₀, -, rfl⟩, h₁, -, rfl⟩ := hs'
  have e : ∀ {g : G} {X : C}, g = 1 → ((S.action.F g).obj X ≅ X) := fun hg =>
    eqToIso (by rw [hg]) ≪≫ S.action.unitIso.app _
  have hu : ∀ {g : G} {X : C}, g = 1 → S.grading.component 1 X →
      S.grading.component 1 ((S.action.F g).obj X) := by
    rintro g X rfl hX
    simpa using S.map_component 1 1 _ hX
  exact (scalarTrace_wordHom_hopf S d V hV (t 0, Component.mk _ 0) (t 1, Component.mk _ 1) ht
    (hu h₀ hX) (hu h₁ hY)).trans (scalarTrace_double_braiding_of_iso _ hX _ hY (e h₀) (e h₁))

/-- **The S-matrix is symmetric.**  A Hopf link has the same invariant with its labels and colours
exchanged. -/
theorem value_hopf_comm {b b' : ColouredBraid S 2} (hw : b.word = hopfWord)
    (hw' : b'.word = hopfWord) (hs : b'.strands = b.strands.reverse) : b'.value = b.value := by
  obtain ⟨w, t, d, V, hV, ht⟩ := b
  obtain ⟨w', t', d', V', hV', ht'⟩ := b'
  obtain rfl : w = hopfWord := hw
  obtain rfl : w' = hopfWord := hw'
  have hs' : [(t' 0, d' (Component.mk _ 0), V' (Component.mk _ 0)),
      (t' 1, d' (Component.mk _ 1), V' (Component.mk _ 1))] =
        [(t 1, d (Component.mk _ 1), V (Component.mk _ 1)),
          (t 0, d (Component.mk _ 0), V (Component.mk _ 0))] := hs
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hs'
  have hu : ∀ (d : Component hopfWord → G) (V : Component hopfWord → C)
      (hV : ∀ c, S.grading.component (d c) (V c)) (a : G × Component hopfWord),
      strandDegree d a = 1 → S.grading.component 1 ((S.action.F a.1).obj (V a.2)) :=
    fun d V hV a ha => ha ▸ S.map_component a.1 (d a.2) _ (hV a.2)
  have h := (wordRow_hopf_iff d (t 0, Component.mk _ 0) (t 1, Component.mk _ 1)).1 ht
  have h' := (wordRow_hopf_iff d' (t' 0, Component.mk _ 0) (t' 1, Component.mk _ 1)).1 ht'
  refine (scalarTrace_wordHom_hopf S d' V' hV' _ _ ht' (hu d' V' hV' _ h'.1)
    (hu d' V' hV' _ h'.2)).trans (Eq.trans ?_ ((scalarTrace_comp_comm k _ _).trans
      (scalarTrace_wordHom_hopf S d V hV _ _ ht (hu d V hV _ h.1) (hu d V hV _ h.2)).symm))
  exact scalarTrace_double_braiding_of_iso _ _ _ _
    (eqToIso (congrArg₂ (fun g X => (S.action.F g).obj X) hs'.1.1 hs'.1.2.2))
    (eqToIso (congrArg₂ (fun g X => (S.action.F g).obj X) hs'.2.1 hs'.2.2.2))

end ColouredBraid

/-- **The Gauss sums.**  The sums `Δ₊` and `Δ₋` run over the invariants of the unknots with framing
`1` and `-1`. -/
theorem neutralGaussSum_eq_sum_colouredBraidTrace {N : ℕ} (I : Fin N → C)
    (hI : ∀ i, S.grading.component 1 (I i)) (positive : Bool)
    (ht : wordRow (fun _ => (1 : G)) ([(0, positive)] : List (Fin (2 - 1) × Bool))
      (slotRow _ fun _ => 1) = slotRow _ fun _ => 1) :
    neutralGaussSum S I hI positive = ∑ i, scalarDim k (I i) *
      colouredBraidTrace S ([(0, positive)] : List (Fin (2 - 1) × Bool)) (fun _ => 1) (fun _ => 1)
        (fun _ => I i) (fun _ => hI i) ht := by
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  have hu : S.grading.component 1 ((S.action.F 1).obj (I i)) := by
    simpa using S.map_component 1 1 _ (hI i)
  have h := scalarTrace_wordHom_kink S (fun _ => 1) (fun _ => I i) (fun _ => hI i) positive
    (1, Component.mk _ 0) (1, Component.mk _ 1) ht hu
  refine Eq.trans ?_ h.symm
  refine (scalarTrace_trivialBraiding_of_iso positive hu (hI i)
    (S.action.unitIso.app _)).symm.trans ?_
  cases positive <;> rfl

end Hopf

section AnomalyFree

open scoped Manifold ContDiff

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) (g : C(M, X)) (z : k)

/-- **The formula in an anomaly free category.**  For the canonical rank `Δ` the surgery invariant
is `Δ^(-m-1) ∑_λ (∏_c dim λ(c)) F(L, λ)`. -/
theorem isXSurgeryInvariant_iff_of_isAnomalyFree [IsAlgClosed k] [Limits.HasFiniteBiproducts C]
    (hS : FurtherTheory.IsAnomalyFree S) :
    IsXSurgeryInvariant k S hS.canonicalRank φ o g z ↔
      ∀ z' : k, (∃ (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (n : ℕ)
        (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : Component w → G)
        (h : IsXBraidSurgery φ w t d o g),
        z' = hS.canonicalRank ^ (-(Fintype.card (Component w) : ℤ) - 1) *
          ∑ l : ∀ c, Fin (N (d c)), (∏ c, scalarDim k (R (d c) (l c))) *
            colouredBraidTrace S w t d (fun c => R (d c) (l c)) (fun c => (hR (d c)).mem (l c))
              h.1) ↔ z' = z := by
  have hG := hS.isModularGraded.isGModular
  have key : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      hS.canonicalRank ^ 2 = ∑ i, scalarDim k (I i) ^ 2 ∧ hS.canonicalRank ≠ 0 := fun N I hI => by
    have := S.grading.monoidalPreadditive
    have := hG.1.linear
    obtain ⟨hmul, hne⟩ := GModular.sum_mul_sum_curl hG hI
    have h : hS.canonicalRank ^ 2 = ∑ i, scalarDim k (I i) ^ 2 := by
      rw [← hmul, sq]
      exact congrArg₂ (· * ·) (hS.neutralGaussSum_eq_canonicalRank hI true).symm
        (hS.neutralGaussSum_eq_canonicalRank hI false).symm
    exact ⟨h, fun h0 => hne (by rw [← h, h0]; simp)⟩
  obtain ⟨N₁, I₁, hI₁⟩ := hG.1.exists_simples 1
  have hr : IsNeutralRank S hS.canonicalRank :=
    (isNeutralRank_iff_sum_sq hG.2.1 S _).2 fun N I hI => (key N I hI).1
  refine forall_congr' fun z' => iff_congr ?_ Iff.rfl
  refine exists_congr fun N => exists_congr fun R => exists_congr fun hR => exists_congr fun n =>
    exists_congr fun w => exists_congr fun t => exists_congr fun d => exists_congr fun h => ?_
  rw [xSurgeryValue_of_gaussSum_eq S _ (key N₁ I₁ hI₁).2 N R (fun a => (hR a).mem)
    (hS.neutralGaussSum_eq_canonicalRank (hR 1) false) w t d h.1]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hG, hr, inferInstance, h⟩⟩

end AnomalyFree

section UnknotValue

open scoped Manifold ContDiff

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)

/-- The unknot without crossings has the dimension of its colour. -/
theorem colouredBraidTrace_unknot_one (d : Component ([] : List (Fin (1 - 1) × Bool)) → G)
    (V : Component ([] : List (Fin (1 - 1) × Bool)) → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d [] (slotRow [] fun _ => 1) = slotRow [] fun _ => 1) :
    colouredBraidTrace S [] (fun _ => 1) d V hV ht = scalarDim k (V (Component.mk _ 0)) := by
  refine Eq.trans (congrArg (scalarTrace k) (Category.comp_id _)) ?_
  exact scalarDim_eq_of_iso k ((ρ_ _) ≪≫ S.action.unitIso.app (V (Component.mk _ 0)))

/-- The unknot without crossings has the value `D⁻²` times the sum of the squared dimensions of the
simple objects whose degree is its label. -/
theorem xSurgeryValue_unknot_label (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i))
    (d : Component ([] : List (Fin (1 - 1) × Bool)) → G)
    (ht : wordRow d [] (slotRow [] fun _ => 1) = slotRow [] fun _ => 1) :
    xSurgeryValue k S D N R hR [] (fun _ => 1) d ht =
      D ^ (-2 : ℤ) * ∑ i, scalarDim k (R (d (Component.mk _ 0)) i) ^ 2 := by
  have : Subsingleton (Component ([] : List (Fin (1 - 1) × Bool))) := ⟨by decide⟩
  let : Unique (Component ([] : List (Fin (1 - 1) × Bool))) := ⟨⟨Component.mk _ 0⟩,
    fun c => Subsingleton.elim _ _⟩
  unfold xSurgeryValue
  rw [show ReshetikhinTuraev.braidClosureValue.signature ([] : List (Fin (1 - 1) × Bool)) = 0 from
    ReshetikhinTuraev.signature_linkingMatrix_nil_one]
  simp only [colouredBraidTrace_unknot_one, zpow_zero, one_mul, Fintype.card_unique,
    Fintype.prod_unique]
  exact congrArg₂ (· * ·) (by norm_num)
    (Fintype.sum_equiv (Equiv.piUnique fun c => Fin (N (d c))) _ _ fun l => (sq _).symm)

/-- **The value of `S¹ × S²`.**  In a spherical category the formula gives `1` for the unknot
without crossings and a constant map. -/
theorem xSurgeryValue_unknot_eq_one (hC : IsSpherical C) {D : k} (hD : IsNeutralRank S D)
    (hD0 : D ≠ 0) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a))
    (ht : wordRow (fun _ => (1 : G)) ([] : List (Fin (1 - 1) × Bool)) (slotRow [] fun _ => 1) =
      slotRow [] fun _ => 1) :
    xSurgeryValue k S D N R (fun a => (hR a).mem) ([] : List (Fin (1 - 1) × Bool)) (fun _ => 1)
      (fun _ => 1) ht = 1 := by
  rw [xSurgeryValue_unknot_label, ← (isNeutralRank_iff_sum_sq hC S D).1 hD _ _ (hR 1)]
  norm_num
  field_simp

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g : C(M, X)}

/-- On a manifold presented by the unknot without crossings, with a map of any degree on the
meridian, the surgery invariant can only be `1`: the sums of the squared dimensions agree in all
degrees. -/
theorem eq_one_of_isXSurgeryInvariant_unknot {D : k} (hS : S.IsGModular) (hD : IsNeutralRank S D)
    (hD0 : D ≠ 0) {d : Component ([] : List (Fin (1 - 1) × Bool)) → G}
    (h : IsXBraidSurgery φ ([] : List (Fin (1 - 1) × Bool)) (fun _ => 1) d o g) {z : k}
    (hz : IsXSurgeryInvariant k S D φ o g z) : z = 1 := by
  have := hS.2.1
  have := S.grading.monoidalPreadditive
  have := hS.1.linear
  choose N R hR using hS.1.exists_simples
  refine ((hz 1).1 ⟨N, R, hR, 1, [], _, d, h, hS, hD, inferInstance, ?_⟩).symm
  rw [xSurgeryValue_unknot_label, KirbyColour.sum_scalarDim_sq_eq hS.1 (hR (d _)) (hR 1),
    ← (isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD _ _ (hR 1)]
  norm_num
  field_simp

end UnknotValue

section Ternary

open scoped Manifold ContDiff

open ShortProofs.SurgeryTernary (ternary root)

variable {X : Type} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* Unit)
  (g : C(sphereThree, X))

/-- **A category with an anomaly.**  For the graded lines of order three and the square root `√3`
the 3-sphere has the surgery invariant `(√3)⁻¹`, whatever the map. -/
theorem isXSurgeryInvariant_sphere_ternary :
    IsXSurgeryInvariant ℂ ternary root φ (Manifold.sphereOrientation 3) g root⁻¹ :=
  ShortProofs.SurgeryTernary.isXSurgeryInvariant_sphere φ g

/-- The two Gauss sums of the lines of order three differ, so this category is not anomaly free. -/
theorem not_isAnomalyFree_ternary : ¬ FurtherTheory.IsAnomalyFree ternary := fun h => by
  obtain ⟨N, R, hR⟩ := ShortProofs.SurgeryTernary.isGModular_ternary.1.exists_simples 1
  have e := h.neutralGaussSum_eq hR
  rw [(ShortProofs.SurgeryTernary.neutralGaussSum_ternary hR).1,
    (ShortProofs.SurgeryTernary.neutralGaussSum_ternary hR).2] at e
  exact mul_ne_zero Complex.I_ne_zero ShortProofs.SurgeryTernary.root_ne_zero (self_eq_neg.1 e)

end Ternary

section Semion

open scoped Manifold ContDiff

open FurtherTheory.Semion (crossed Two linkingForm unitI)

/-- The semion category graded by its group of labels is modular, and `1` is a rank of its neutral
component. -/
theorem isGModular_semion : crossed.IsGModular ∧ IsNeutralRank crossed 1 := by
  have hG : crossed.IsGModular := by
    let : Fintype {g : Two // (MonoidHom.id Two) g = 1} := Fintype.ofFinite _
    have : Subsingleton {g : Two // (MonoidHom.id Two) g = 1} :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    rw [GRibbonSanity.isGModular_vecG_iff _ _ Function.surjective_id,
      Matrix.det_eq_elem_of_subsingleton _ ⟨1, rfl⟩]
    simp
  refine ⟨hG, (isNeutralRank_iff_sum_sq hG.2.1 _ _).2 fun N I hI => ?_⟩
  obtain ⟨rfl, hl⟩ := FurtherTheory.Semion.isLine_of_isRepresentativeSimples hI
  rw [Fin.sum_univ_one, FurtherTheory.Semion.scalarDim_of_isLine (hl 0)]

variable {X : Type v} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* Two)

/-- **An example with a non-trivial group.**  In the semion category graded by the group of order
two the 3-sphere has the surgery invariant `1`, whatever the map. -/
theorem isXSurgeryInvariant_sphere_semion (g : C(sphereThree, X)) :
    IsXSurgeryInvariant ℂ crossed 1 φ (Manifold.sphereOrientation 3) g 1 := by
  obtain ⟨hG, hr⟩ := isGModular_semion
  have : SimplyConnectedSpace sphereThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  intro z'
  constructor
  · rintro ⟨N, R, hR, n, w, t, d, h, -, -, -, rfl⟩
    rw [FurtherTheory.Semion.xSurgeryValue_eq hR]
    have h0 : linkingForm w d = 0 := by
      simp [linkingForm, FurtherTheory.XBraidSurgery.eq_one h]
    simp [h0]
  · rintro rfl
    choose N R hR using hG.1.exists_simples
    refine ⟨N, R, hR, 0, [], _, _, isXBraidSurgery_empty φ g, hG, hr, inferInstance, ?_⟩
    rw [xSurgeryValue_empty, inv_one, one_mul]
    exact (scalarDim_unit ℂ hG.1.unit_end).symm

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g : C(M, X)}

/-- **The map matters.**  In the semion category the only candidate is `i` to the power of the
quadratic form of the linking matrix in the labels of the meridians. -/
theorem eq_of_isXSurgeryInvariant_semion {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → Two}
    {d : Component w → Two} (h : IsXBraidSurgery φ w t d o g) {z : ℂ}
    (hz : IsXSurgeryInvariant ℂ crossed 1 φ o g z) :
    z = Complex.I ^ linkingForm w d := by
  obtain ⟨hG, hr⟩ := isGModular_semion
  choose N R hR using hG.1.exists_simples
  refine ((hz _).1 ⟨N, R, hR, n, w, t, d, h, hG, hr, inferInstance, ?_⟩).symm
  rw [FurtherTheory.Semion.xSurgeryValue_eq hR, Units.val_zpow_eq_zpow_val]
  rfl

/-- The closure of the braid `σ₀ σ₁` is an unknot with framing `2`, which presents the projective
space.  In the semion category its surgery invariant can only be `1` for a map of trivial degree on
the meridian, and `-1` for one of non-trivial degree. -/
theorem eq_of_isXSurgeryInvariant_semion_two {t : Fin 3 → Two}
    {d : Component ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) → Two}
    (h : IsXBraidSurgery φ ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) t d o g) {z : ℂ}
    (hz : IsXSurgeryInvariant ℂ crossed 1 φ o g z) :
    z = if d (Component.mk _ 0) = 1 then 1 else -1 := by
  have : Subsingleton (Component ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool))) :=
    ⟨by decide⟩
  let : Unique (Component ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool))) :=
    ⟨⟨Component.mk _ 0⟩, fun c => Subsingleton.elim _ _⟩
  have h2 : ReshetikhinTuraev.linkingMatrix ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool))
      (Component.mk _ 0) (Component.mk _ 0) = 2 := by decide
  have h3 : ∀ a : Two, a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rw [eq_of_isXSurgeryInvariant_semion φ h hz, linkingForm, Fintype.sum_unique,
    Fintype.sum_unique]
  change Complex.I ^ (ReshetikhinTuraev.linkingMatrix _ (Component.mk _ 0) (Component.mk _ 0) *
    (((d (Component.mk _ 0)).toAdd.val : ℤ) * ((d (Component.mk _ 0)).toAdd.val : ℤ))) = _
  rw [h2]
  rcases h3 (d (Component.mk _ 0)) with h4 | h4
  · simp [h4]
  · rw [h4, if_neg (by decide), toAdd_ofAdd, ZMod.val_one]
    norm_num

end Semion

section RowLoop

open scoped Manifold ContDiff

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation I M} {g : C(M, X)}

/-- **The degrees multiply from left to right.**  In a presentation by surgery on a labelled closed
braid the product of the degrees of the slots, from left to right, is the class of the image of one
loop, which runs clockwise from the viewer's point `-i` around all slots, along the boundary of the
rectangle with the corners `-1/2 ± i` and `n - 1/2 ± i`.  With the opposite order of products in the
fundamental group this fails as soon as the degrees do not commute. -/
theorem rowDegree_eq (hn : 0 < n) (h : IsXBraidSurgery φ w t d o g) :
    ∃ (m : ℕ) (f : Fin m → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (T : Knot.Tube L.toSphere) (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (g' : C(M, X)),
      Braid.IsClosedBraidFrom w f L ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o σ ∧ g.Homotopic g' ∧
      (∀ a : Fin n, ∃ p : Path x x,
        (∀ s, p s = g' (σ (Knot.stereoInv
          (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (slotLoop a (s : ℝ))) 0)))) ∧
        φ (FundamentalGroup.Concat.mk p) = strandDegree d (t a, Component.mk w a)) ∧
      ∃ p : Path x x,
        (∀ s, p s = g' (σ (Knot.stereoInv
          (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (RowLoop.around n s)) 0)))) ∧
        φ (FundamentalGroup.Concat.mk p) = rowDegree d (slotRow w t) :=
  RowLoop.exists_path_around hn h

end RowLoop

end DefectTQFT.SurgeryInvariantSanity
